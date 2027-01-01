"""Rejection tests for verification/paper_extensions/check.py.

Part 1 changes the witness in memory and calls the same `check_witness` that check.py calls on the file: each
changed witness must be rejected for the stated reason, and the unchanged witness must pass. Part 2 starts
check.py with an output directory it must refuse (an existing one, the input folders, a place outside .review,
an existing file, none at all): each start must fail before any computation and must leave every file of the
unit and of results/ unchanged. Nothing is written outside the given output directory.

Every check is an explicit `require`; -O and -OO run the same checks, and check.py is started with the same
optimisation level.
"""
from pathlib import Path
import argparse
import copy
import hashlib
import json
import platform
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check
from check import ROOT, require

INPUTS = (*check.INPUTS, 'verification/paper_extensions/regressions.py')


def tree(folder):
    """Every file below a folder with its SHA-256."""
    return {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(folder.rglob('*')) if p.is_file() and '__pycache__' not in p.parts}


def witness_cases(G, base, original):
    """(name, expected part of the message, changed witness)."""

    def changed(edit):
        w = copy.deepcopy(original)
        edit(w)
        return w

    def set_state(key, position, text):
        def edit(w):
            require(w[key][position] != text, 'A mutation changes nothing')
            w[key][position] = text
        return edit

    def set_field(key, field, value):
        def edit(w):
            require(w[key][field] != value, 'A mutation changes nothing')
            w[key][field] = value
        return edit

    return [
        ('a state of P replaced by a state that is not a legal successor', 'illegal move in P',
         changed(set_state('P_states', 10, 'abc/hij;B'))),
        ('the side to move of one state of P changed', 'illegal move in P',
         changed(set_state('P_states', 10, 'chj/abf;G'))),
        ('a state of R replaced by a state that is not a legal successor', 'illegal move in R',
         changed(set_state('R_states', 4, 'abc/hij;G'))),
        ('a state of P repeated inside P', 'P repeats a state',
         changed(set_state('P_states', 20, original['P_states'][18]))),
        ('an inner state of R replaced by an inner state of P', 'P and R share an inner state',
         changed(set_state('R_states', 4, original['P_states'][43]))),
        ('claimed distance 52 instead of 51', 'static distance of the current state',
         changed(set_field('static', 'distance', 52))),
        ('claimed distance 50 instead of 51', 'static distance of the current state',
         changed(set_field('static', 'distance', 50))),
        ('claimed value L instead of W', 'static distance of the current state',
         changed(set_field('static', 'value', 'L'))),
        ('original distance 8 instead of 7', 'original value of the current state',
         changed(set_field('original', 'distance', 8))),
        ('one state of P removed', 'states of P', changed(lambda w: w['P_states'].pop(40))),
        ('R does not return to the start', 'P does not begin, or R does not end, at the start',
         changed(set_state('R_states', 9, 'cgj/ade;B'))),
        ('a state name that is not canonical', 'Not a canonical state name',
         changed(set_state('P_states', 1, 'gfc/adh;G'))),
        ('k = 6 added to the checked values', 'witness k', changed(lambda w: w['k_checked'].append(6))),
    ]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    out = check.prepare_output(args.output)
    before = {n: check.sha(ROOT / n) for n in INPUTS}
    trees_before = (tree(HERE), tree(ROOT / 'results'))
    started = time.time()
    out.mkdir(parents=True)
    target = out / 'REGRESSIONS.json'
    report = dict(status='RUNNING', command=[sys.executable, *sys.orig_argv[1:]], python=sys.version,
                  python_optimize=sys.flags.optimize, platform=platform.platform(), source_sha256=before,
                  scope='Rejection tests of verification/paper_extensions/check.py: changed witnesses in memory '
                        'and refused output directories.', witness_cases=[], output_cases=[])

    def save():
        target.write_bytes((json.dumps(report, ensure_ascii=False, indent=2) + '\n').encode('utf-8'))

    save()
    try:
        # Part 1: the witness
        G = check.Graph()
        base, _, _, _ = check.stage0(G)
        original = check.load_json(HERE / 'witness_mk51.json')
        accepted = check.check_witness(G, base, original)
        require(all(accepted['policies'][p]['static'] == ['W', 51] for p in check.POLICIES),
                'The unchanged witness does not give distance 51')
        report['unchanged_witness'] = 'accepted: distance 51 under P, L and D'
        for name, reason, witness in witness_cases(G, base, original):
            require(witness != original, 'A mutation changes nothing: ' + name)
            try:
                check.check_witness(G, base, witness)
            except ValueError as error:
                message = str(error)
            else:
                raise ValueError('A changed witness was accepted: ' + name)
            require(reason in message, 'Wrong rejection reason for "' + name + '": ' + message)
            report['witness_cases'].append(dict(case=name, expected_part_of_message=reason, message=message,
                                                result='rejected'))
            save()
        require(original == check.load_json(HERE / 'witness_mk51.json'), 'The witness in memory was changed')
        # Part 2: the output directory
        existing = out / 'existing_directory'
        existing.mkdir()
        a_file = out / 'existing_file'
        a_file.write_bytes(b'not a directory\n')
        outside = ROOT / 'paper_extensions_output_outside_review'
        inside_unit = HERE / 'records' / 'overwrite_attempt'
        inside_results = ROOT / 'results' / 'overwrite_attempt'
        for path in (outside, inside_unit, inside_results):
            require(not path.exists(), 'A path of the output tests already exists: ' + str(path))
        cases = [
            ('an existing output directory', ['--output', str(existing)], 'Use a new output directory'),
            ('the folder of the unit itself', ['--output', str(HERE)], 'output overlaps protected input'),
            ('a new folder inside the unit', ['--output', str(inside_unit)], 'output overlaps protected input'),
            ('the stored results', ['--output', str(ROOT / 'results')], 'output overlaps protected input'),
            ('a new folder inside the stored results', ['--output', str(inside_results)],
             'output overlaps protected input'),
            ('a folder outside .review', ['--output', str(outside)], 'Output must be below .review'),
            ('an existing file', ['--output', str(a_file)], 'output directory is not a directory'),
            ('no output directory', [], 'the following arguments are required: --output'),
        ]
        flags = ['-O'] * sys.flags.optimize + ['-X', 'utf8', '-B']
        for name, arguments, reason in cases:
            begun = time.time()
            proc = subprocess.run([sys.executable, *flags, str(HERE / 'check.py'), *arguments], cwd=ROOT,
                                  stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  text=True, encoding='utf-8', errors='replace')
            seconds = round(time.time() - begun, 3)
            require(proc.returncode != 0, 'check.py accepted ' + name)
            require(reason in proc.stdout, 'Wrong refusal for ' + name + ': ' + proc.stdout[-600:])
            require('engine PASS' not in proc.stdout and 'RUNNING' not in proc.stdout,
                    'check.py computed before refusing ' + name)
            report['output_cases'].append(dict(case=name, arguments=arguments, exit_code=proc.returncode,
                                               expected_part_of_message=reason, seconds=seconds,
                                               last_line=proc.stdout.strip().splitlines()[-1], result='refused'))
            save()
        require(not any(p.exists() for p in (outside, inside_unit, inside_results)), 'A refused output was created')
        require(list(existing.iterdir()) == [] and a_file.read_bytes() == b'not a directory\n',
                'A refused output was written to')
        require(trees_before == (tree(HERE), tree(ROOT / 'results')) and
                before == {n: check.sha(ROOT / n) for n in INPUTS}, 'A file of the unit or of results/ changed')
    except Exception as error:
        report.update(status='FAIL', exit_code=1, error=type(error).__name__ + ': ' + str(error),
                      total_seconds=round(time.time() - started, 3))
        save()
        raise
    report.update(status='PASS', exit_code=0, input_bytes_unchanged=True,
                  witness_mutations_rejected=len(report['witness_cases']),
                  outputs_refused=len(report['output_cases']), total_seconds=round(time.time() - started, 3))
    save()
    print('PASS: unchanged witness accepted / ' + str(len(report['witness_cases'])) +
          ' changed witnesses rejected / ' + str(len(report['output_cases'])) + ' output directories refused')


if __name__ == '__main__':
    main()

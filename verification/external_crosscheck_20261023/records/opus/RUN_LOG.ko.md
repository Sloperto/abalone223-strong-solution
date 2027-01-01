# Opus independent_crosscheck 실행 기록 (2026-10-23, Claude)

외부 코드. 원본은 ../opus_received/ 에 그대로 두고 여기 사본에서 경로 두 줄만 고쳐 실행(python -I -B; structural.py는 rdef.py를 기본 인코딩으로 읽다 실패해 -X utf8을 더해 다시 실행).
- solver.py: open('/tmp/.../indep.json') -> open('indep.json')
- rdef.py: RSourceTable 경로 -> 저장소의 formal/Abalone/RSourceTable.lean

## 결과
solver: WDL 4880 1820 1700 / max dist 12 count 24 / passes 4 / raw edges 55272
claims: A 600/0/520, B 2160/72/8, S 844/620/216, N 540/792/908, E 736/336/48 (v1 MAIN 404-407행과 일치)
  ejection criterion mismatches 0; center max DTM owner 7 / waiting 8 (dg); 24 orbit True; sym consistent True
  이름 붙은 13국면의 값·거리: results/tablebase.tsv와 모두 일치
rdef: R0 1772 (IV 404, V 1104, III 44, II 220), C 12, C∩R0 0, R0∪C 1784; table bits 1784, mine==table True
structural: B candidates 120 (D72 W40 L8); S: L_S 216 True, W_S 844 True; N 540 908 True True; E 736 48 True True

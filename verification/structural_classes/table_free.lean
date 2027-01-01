import Lean
import Abalone.StructuralClassBridge
import Abalone.StructuralProse
import Abalone.StructuralProseRest
import Abalone.StructuralSDefense
import Abalone.StructuralRound
open Lean

/-- Every constant reachable from `start` through types and values, not passing through `stops`. -/
partial def reachable (env : Environment) (stops : List Name) (start : Name) : NameSet := Id.run do
  let mut seen : NameSet := NameSet.empty
  let mut todo := [start]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if stops.contains n then continue
    if let some info := env.find? n then
      let mut deps := info.type.getUsedConstants.toList
      if let some v := info.value? (allowOpaque := true) then
        deps := deps ++ v.getUsedConstants.toList
      if let .inductInfo v := info then
        deps := deps ++ v.ctors
      todo := deps ++ todo
  return seen

def modulesOf (env : Environment) (names : NameSet) : List String :=
  let found := names.foldl (init := NameSet.empty) fun acc n =>
    match env.getModuleIdxFor? n with
    | some idx =>
      let name := env.header.moduleNames[idx.toNat]!
      if (`Abalone).isPrefixOf name then acc.insert name else acc
    | none => acc
  (found.toList.map toString).mergeSort

def scanNames : List Name :=
  [`Abalone.StructuralChapter.word, `Abalone.StructuralChapter.scan_ok,
   `Abalone.StructuralChapter.claims_ok, `Abalone.StructuralChapter.step_all,
   `Abalone.StructuralChapter.q_ab, `Abalone.StructuralChapter.claim_at,
   `Abalone.StrongSolution.allBoards, `Abalone.StrongSolution.allBoards_cover]

/-- The rest of the prose reads the status of boards from the search, not from these. -/
def restNames : List Name :=
  [`Abalone.StrongSolution.strong_solution, `Abalone.StructuralWin.W, `Abalone.StructuralWin.L,
   `Abalone.LevelCheck.wlev, `Abalone.LevelCheck.llev]

/-- The theorems of a module. -/
def theoremsOf (env : Environment) (module : Name) : List Name :=
  env.constants.fold (init := []) fun acc n info =>
    match env.getModuleIdxFor? n, info with
    | some idx, .thmInfo _ => if env.header.moduleNames[idx.toNat]! == module then n :: acc else acc
    | _, _ => acc

run_cmd do
  let env ← getEnv
  -- Every theorem of the table-free module, and the scanning control.
  for t in theoremsOf env `Abalone.StructuralClasses ++ [`Abalone.StructuralChapter.dbg_W] do
    let used := reachable env [] t
    logInfo m!"REPORT {t} | {scanNames.filter used.contains} | {modulesOf env used}"
  -- DN-B: no table either; R's non-loss is allowed.
  for t in theoremsOf env `Abalone.StructuralDNB do
    let used := reachable env [] t
    logInfo m!"DNB {t} | {scanNames.filter used.contains} | {modulesOf env used}"
  -- E-DIRECT: no table either; R's non-loss is allowed.
  for t in theoremsOf env `Abalone.StructuralEDirect do
    let used := reachable env [] t
    logInfo m!"EDIRECT {t} | {scanNames.filter used.contains} | {modulesOf env used}"
  -- DN-S: no table either; R's non-loss is allowed.
  for t in theoremsOf env `Abalone.StructuralDNS do
    let used := reachable env [] t
    logInfo m!"DNS {t} | {scanNames.filter used.contains} | {modulesOf env used}"
  -- S-CURRENT: no table either; R's non-loss is allowed.
  for t in theoremsOf env `Abalone.StructuralSCurrent do
    let used := reachable env [] t
    logInfo m!"SCUR {t} | {scanNames.filter used.contains} | {modulesOf env used}"
  -- The prose's tables: no table either; R's non-loss is allowed.
  for t in theoremsOf env `Abalone.StructuralProse do
    let used := reachable env [] t
    logInfo m!"PROSE {t} | {scanNames.filter used.contains} | {modulesOf env used}"
  -- The rest of the prose: no table either; the search and R's non-loss are allowed.
  for t in theoremsOf env `Abalone.StructuralProseRest do
    let used := reachable env [] t
    logInfo m!"REST {t} | {scanNames.filter used.contains} | {modulesOf env used}"
    logInfo m!"RESTNAMED {t} | {restNames.filter used.contains}"
  -- S-CURRENT's conclusion: no table either; the search, R's non-loss and its foundation are allowed.
  for t in theoremsOf env `Abalone.StructuralSDefense do
    let used := reachable env [] t
    logInfo m!"DEFENSE {t} | {scanNames.filter used.contains} | {modulesOf env used}"
    logInfo m!"DEFNAMED {t} | {restNames.filter used.contains}"
  -- The structural trichotomy: no table, level table or search; R's non-loss and its bit table are allowed.
  for t in theoremsOf env `Abalone.StructuralRound do
    let used := reachable env [] t
    logInfo m!"ROUND {t} | {scanNames.filter used.contains} | {modulesOf env used}"
    logInfo m!"ROUNDNAMED {t} | {restNames.filter used.contains}"
  -- The bridge: every theorem, completeness and the budgets included, without a stop.
  for t in theoremsOf env `Abalone.StructuralClassBridge do
    let used := reachable env [] t
    logInfo m!"BRIDGE {t} | {scanNames.filter used.contains} | {modulesOf env used}"
  -- The chapter's theorems the bridge names directly.
  let direct := (theoremsOf env `Abalone.StructuralClassBridge).foldl (init := NameSet.empty) fun acc t =>
    match env.find? t with
    | some info =>
      let deps := info.type.getUsedConstants.toList ++
        ((info.value? (allowOpaque := true)).map (·.getUsedConstants.toList)).getD []
      deps.foldl (init := acc) fun a d =>
        match env.find? d, env.getModuleIdxFor? d with
        | some (.thmInfo _), some idx =>
          if [`Abalone.StructuralChapter, `Abalone.StructuralChapterCheck, `Abalone.StructuralChapterFamilies].contains
              env.header.moduleNames[idx.toNat]! then a.insert d else a
        | _, _ => a
    | none => acc
  logInfo m!"CHAPTER_USES {direct.toList}"

import Lean.Elab.Frontend
import HBL.V7.Original50Splice
run_elab do
  let initial ← Lean.MonadEnv.getEnv
  let opts ← Lean.MonadOptions.getOptions
  IO.FS.writeFile "live13" "checking-base"
  let input ← IO.FS.readFile "part13.base"
  let (base, report) ← Lean.Elab.process input initial (opts.setBool `Elab.async false) (some "part13.base")
  let mut log := ""
  for msg in report.toList do
    log := log ++ (← msg.toString)
  IO.FS.writeFile "out13.base" log
  if report.hasErrors then
    throwError "Base module failed"
  let mut ctx := base
  IO.FS.writeFile "live13" "ready"
  for _i in [:20000] do
    if ← System.FilePath.pathExists "quit13" then
      break
    if ← System.FilePath.pathExists "go13" then
      let name ← IO.FS.readFile "go13"
      IO.FS.removeFile "go13"
      let src ← IO.FS.readFile ("part13." ++ name)
      if name.startsWith "all" then
        ctx := base
      let (env', msgs) ← Lean.Elab.process src ctx (opts.setBool `Elab.async false) (some ("part13." ++ name))
      let mut s := ""
      for msg in msgs.toList do
        s := s ++ (← msg.toString)
      IO.FS.writeFile ("out13." ++ name) s
      if !msgs.hasErrors then
        ctx := env'
      IO.FS.writeFile "live13" name
    else
      IO.sleep 500

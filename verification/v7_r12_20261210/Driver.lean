import Lean.Elab.Frontend
import HBL.V7.Original50Splice
run_elab do
  let base ← Lean.MonadEnv.getEnv
  let opts ← Lean.MonadOptions.getOptions
  let mut ctx := base
  IO.FS.writeFile "live12" "ready"
  for _i in [:3000] do
    if ← System.FilePath.pathExists "quit12" then
      break
    if ← System.FilePath.pathExists "go12" then
      let name ← IO.FS.readFile "go12"
      IO.FS.removeFile "go12"
      let src ← IO.FS.readFile ("part12." ++ name)
      if name.startsWith "all" then
        ctx := base
      let (env', msgs) ← Lean.Elab.process src ctx (opts.setBool `Elab.async false) (some ("part12." ++ name))
      let mut s := ""
      for msg in msgs.toList do
        s := s ++ (← msg.toString)
      IO.FS.writeFile ("out12." ++ name) s
      if !msgs.hasErrors then
        ctx := env'
      IO.FS.writeFile "live12" name
    else
      IO.sleep 500

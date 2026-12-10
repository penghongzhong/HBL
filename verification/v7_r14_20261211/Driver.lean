import Lean.Elab.Frontend
import HBL.V7.Original41Weight
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
run_elab do
  let initial ← Lean.MonadEnv.getEnv
  let opts ← Lean.MonadOptions.getOptions
  let base := initial
  let mut ctx := base
  IO.FS.writeFile "live14" "ready"
  for _i in [:20000] do
    if ← System.FilePath.pathExists "quit14" then
      break
    if ← System.FilePath.pathExists "go14" then
      let name ← IO.FS.readFile "go14"
      IO.FS.removeFile "go14"
      let src ← IO.FS.readFile ("part14." ++ name)
      if name.startsWith "all" then
        ctx := base
      let (env', msgs) ← Lean.Elab.process src ctx (opts.setBool `Elab.async false) (some ("part14." ++ name))
      let mut s := ""
      for msg in msgs.toList do
        s := s ++ (← msg.toString)
      IO.FS.writeFile ("out14." ++ name) s
      if !msgs.hasErrors then
        ctx := env'
      IO.FS.writeFile "live14" name
    else
      IO.sleep 500

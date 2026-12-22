theorem test : True := by
  haveI : False := True.intro
  exact True.intro

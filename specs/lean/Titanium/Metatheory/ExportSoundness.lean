import Titanium.Frontend.Export

namespace Titanium.Metatheory

open Titanium.Kernel
open Titanium.Frontend.Export

/-- Positive fixture with universe ops `#US`, `#UM`, `#UIM`, `#AX`, and `#DEF`. -/
def exportValidUnivDef : String :=
  "0.1.0\n" ++
  "1 #US 0\n" ++
  "2 #UM 1 0\n" ++
  "3 #UIM 2 0\n" ++
  "1 #ES 0\n" ++
  "2 #ES 1\n" ++
  "3 #EC 1\n" ++
  "#AX 1 2\n" ++
  "#DEF 2 2 1\n"

/-- Negative fixture: `#AX` with dangling unbound `BVar 0`. -/
def exportRejectUnboundBVar : String :=
  "0.1.0\n" ++
  "1 #EV 0\n" ++
  "#AX 1 1\n"

theorem checkExportText_validPropId :
    (checkExportChars 20 exportValidPropId.toList).isOk = true :=
  rfl

theorem checkExportText_validUnivDef :
    (checkExportChars 20 exportValidUnivDef.toList).isOk = true :=
  rfl

theorem checkExportText_rejectIllTypedDef :
    (checkExportChars 20 exportRejectIllTypedDef.toList).isOk = false :=
  rfl

theorem checkExportText_rejectUnboundBVar :
    (checkExportChars 20 exportRejectUnboundBVar.toList).isOk = false :=
  rfl

theorem compileExportToTeBc_validPropId_passes_arena :
    match compileExportCharsToTeBc exportValidPropId.toList with
    | some prog => ExprArena.runArenaBytes (ExprArena.encodeArenaProgram prog) = 0
    | none => False :=
  rfl

theorem compileExportToTeBc_validConstApp_passes_arena :
    match compileExportCharsToTeBc exportValidConstApp.toList with
    | some prog => ExprArena.runArenaBytes (ExprArena.encodeArenaProgram prog) = 0
    | none => False :=
  rfl

theorem compileExportToTeBc_rejectIllTypedDef_fails_arena :
    match compileExportCharsToTeBc exportRejectIllTypedDef.toList with
    | some prog => ExprArena.runArenaBytes (ExprArena.encodeArenaProgram prog) = 1
    | none => False :=
  rfl

theorem parseExportChars_rejectOverwriteExpr :
    (parseExportChars "0.1.0\n1 #ES 0\n1 #ES 1\n".toList).isOk = false :=
  rfl

theorem parseExportChars_rejectOverwriteLevel :
    (parseExportChars "0.1.0\n1 #US 0\n1 #US 0\n".toList).isOk = false :=
  rfl

theorem parseExportChars_rejectDotBypassAfterLine1 :
    (parseExportChars "0.1.0\n1 #ES 0\nfoo.bar\n".toList).isOk = false :=
  rfl

theorem parseExportChars_rejectBareIntLine :
    (parseExportChars "0.1.0\n42\n".toList).isOk = false :=
  rfl

theorem checkExportChars_validBiAndNi :
    (checkExportChars 20
      "0.1.0\n1 #NS 0 Nat\n2 #NI 1 0\n1 #ES 0\n2 #EP #BD 1 1 1\n3 #EV 0\n4 #EL #BD 1 1 3\n#DEF 2 2 4\n".toList).isOk = true :=
  rfl

theorem checkExportChars_rejectEcUnivArityMismatch :
    (checkExportChars 8 "0.1.0\n1 #ES 0\n#AX 1 1\n2 #EC 1 0\n#AX 2 2\n".toList).isOk = false :=
  rfl

theorem parseExportChars_rejectInvalidBinderInfo :
    (parseExportChars "0.1.0\n1 #ES 0\n2 #EP foo 1 1 1\n".toList).isOk = false :=
  rfl

theorem parseExportChars_validQuot :
    (parseExportChars "0.1.0\n#QUOT\n1 #ES 0\n#AX 1 1\n".toList).isOk = true :=
  rfl

theorem parseExportChars_rejectDupQuot :
    (parseExportChars "0.1.0\n#QUOT\n#QUOT\n".toList).isOk = false :=
  rfl

theorem parseExportChars_rejectEmpty :
    (parseExportChars "".toList).isOk = false :=
  rfl

set_option maxRecDepth 20000 in
theorem checkExportChars_validUnivPoly :
    (checkExportChars 8
      "0.1.0\n1 #NS 0 u\n1 #UP 1\n1 #ES 1\n#AX 10 1 1\n2 #US 0\n3 #ES 2\n4 #EC 10 2\n#DEF 11 3 4\n".toList).isOk = true :=
  rfl

set_option maxRecDepth 20000 in
theorem checkExportChars_validIndAndProj :
    (checkExportChars 8
      ("0.1.0\n1 #NS 0 MyPair\n2 #NS 0 mk\n1 #US 0\n1 #ES 0\n2 #ES 1\n" ++
       "3 #EC 1\n4 #EP #BD 0 1 3\n5 #EP #BD 0 1 4\n" ++
       "#IND 0 1 2 1 2 5\n6 #EC 1\n#AX 3 6\n7 #EC 3\n8 #EJ 1 0 7\n#DEF 4 1 8\n").toList).isOk = true :=
  rfl

set_option maxRecDepth 20000 in
theorem checkExportChars_rejectNonPositiveInd :
    (checkExportChars 8
      ("0.1.0\n1 #ES 0\n2 #EC 1\n3 #EP #BD 0 2 1\n4 #EP #BD 0 3 2\n" ++
       "#IND 0 1 1 1 2 4\n").toList).isOk = false :=
  rfl

set_option maxRecDepth 20000 in
theorem checkExportChars_validNatLit :
    (checkExportChars 8
      "0.1.0\n1 #NS 0 Nat\n1 #US 0\n1 #ES 1\n#AX 1 1\n2 #EC 1\n3 #EN 42\n#DEF 2 2 3\n".toList).isOk = true :=
  rfl

set_option maxRecDepth 20000 in
theorem checkExportChars_rejectProjOOB :
    (checkExportChars 8
      ("0.1.0\n1 #US 0\n1 #ES 0\n2 #ES 1\n3 #EC 1\n4 #EP #BD 0 1 3\n" ++
       "#IND 0 1 2 1 2 4\n5 #EC 1\n#AX 3 5\n6 #EC 3\n7 #EJ 1 1 6\n#DEF 4 1 7\n").toList).isOk = false :=
  rfl

end Titanium.Metatheory

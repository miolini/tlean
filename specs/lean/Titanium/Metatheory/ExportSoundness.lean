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

theorem parseExportChars_rejectEcUnivArgs :
    (parseExportChars "0.1.0\n1 #ES 0\n#AX 1 1\n2 #EC 1 0\n".toList).isOk = false :=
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

end Titanium.Metatheory

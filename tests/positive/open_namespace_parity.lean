def DemoOpenA.x : Nat := 1
def DemoOpenB.y : Nat := 2
def ZModTest.χ₄ : Nat := 4

open DemoOpenA in
def useOpenInA : Nat := x

open DemoOpenA in
open DemoOpenB in
def useOpenInNested : Nat := x + y

open DemoOpenA
def useOpenA : Nat := x
def useDottedUnicode : Nat := ZModTest.χ₄

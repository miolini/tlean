def DemoScoped.x : Nat := 1

open DemoScoped in
def okScoped : Nat := x

def badOutOfScope : Nat := x

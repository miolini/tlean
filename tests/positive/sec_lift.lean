section
variable (A : Type) (x : A) (B : Type) (f : A → B)
def convert : B := f x
end
def out : Nat := convert Nat 4 Nat (fun n => n)

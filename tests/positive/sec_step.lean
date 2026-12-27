section
variable (A : Type) (f : A → A) (x : A)
def pick : A := f x
end
def out : Nat := pick Nat (fun a => a) 4

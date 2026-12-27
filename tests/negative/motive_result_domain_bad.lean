universe u v

def resultAt (α : Type u) (C : α → Sort v) (a : α) : Sort v := C a

def viaMotive (α : Type u) (a : α) : Type u := resultAt α (fun (_x : Prop) => α) a

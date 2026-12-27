universe u v

def resultAt (α : Type u) (C : α → Sort v) (a : α) : Sort v := C a

def viaMotive (α : Type u) (a : α) : Prop := resultAt α (fun _ => a = a) a

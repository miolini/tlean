namespace First
def Id : Nat := 1
section Helpers
def helper : Nat := Id
end Helpers
namespace Inner
def nested : Nat := helper
end Inner
end First
namespace Second
def Id : Bool := true
def other : Bool := Id
end Second
def outer : Nat := First.Inner.nested
def another : Bool := Second.Id

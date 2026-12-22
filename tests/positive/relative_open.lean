namespace A.B
theorem foo : True := True.intro
end A.B
namespace A
open B in
theorem bar : True := foo
end A

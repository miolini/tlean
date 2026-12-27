import Mathlib.Data.Int.Cast.Basic

theorem neq (n m : Nat) (h : (n : Int) ≠ (m : Int)) : (↑n : Int) ≠ m := h

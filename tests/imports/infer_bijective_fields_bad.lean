import Mathlib.Data.Fintype.EquivFin
theorem genericBoth {A B : Type} [Fintype A] [Fintype B] (f : A → B) (hi : Function.Injective f)
    (hcard : Fintype.card A = Fintype.card B) (u : B) : ∃! p : A, u = f p := by
  have hbij := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi, hcard.symm⟩
  obtain ⟨p, hp⟩ := hbij.2 u
  exact ⟨p, hp.symm, fun q hq => hbij.1 (hq.symm.trans hp.symm)⟩

module

public import ComplexGeometry.Sheaf.Comparison.Real.SingularHolomorphic

/-!
# Čech cocycles and singular cocycles

A singular cocycle and a Čech cocycle of degree two with the same class differ by the total
coboundary of a cochain on the members of the cover and a function on the intersections.
-/

@[expose] public section
open CategoryTheory TopologicalSpace Opposite
open scoped Simplicial

namespace ComplexGeometry.CechSingular
open ANNS ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
open Integral.CechSimplicial Integral.FirstQuadrant Comparison

variable {X : TopCat.{0}} {ι : Type} {U : ι → Opens X} {G : Type} [AddCommGroup G]

/-- A singular cocycle with the class of a Čech cocycle of degree two differs from it by the total
coboundary of two cochains. -/
theorem exists_total_primitive (hU : iSup U = ⊤) (c : A (GX X G) U 2) (hc : d (GX X G) U 2 c = 0)
    (a : SC (G := G) (SmallSingular.singular X) 2)
    (h : ordinaryClass X G 2 a = toSingular hU G 2 (cl c hc)) :
    ∃ (b : Cochain (patches U) G 1 0) (f : Cochain (patches U) G 0 1),
      augmentation (patches U) G 2 (restrict (union (patches U)).ι 2 a).val =
        differential (patches U) G 1 0 b ∧
      coboundary (patches U) G 1 0 b = differential (patches U) G 0 1 f ∧
      coboundary (patches U) G 0 1 f = -embed U G 2 c := by
  let K := signedDiagram (patches U) G
  let z₁ := unionCycle (patches U) G 2 (restrict (union (patches U)).ι 2 a)
  let z₂ := cycle c hc
  have h₁ : cls (patches U) G 2 z₁ = cls (patches U) G 2 z₂ := by
    have h₂ := congrArg (toTotal hU G 2) h
    rw [toTotal_class, toTotal_toSingular, fromCover_cl] at h₂
    exact h₂
  obtain ⟨y, hy⟩ := (Submodule.Quotient.eq _).mp h₁
  have hd : K.d y.val = z₁.val - z₂.val := congrArg Subtype.val hy
  let u : Ambient (Terms (patches U) G) := y.val
  have hv (p q : ℕ) : K.d u p q = z₁.val p q - z₂.val p q := congrFun (congrFun hd p) q
  have e₀ := hv 0 2
  have e₁ := hv 1 1
  have e₂ := hv 2 0
  let w := augmentation (patches U) G 2 (restrict (union (patches U)).ι 2 a).val
  have a₀ : z₁.val 0 2 = w := single_same (Terms (patches U) G) 0 2 w
  have a₁ : z₁.val 1 1 = 0 := single_left (Terms (patches U) G) (by decide) 2 1 w
  have a₂ : z₁.val 2 0 = 0 := single_left (Terms (patches U) G) (by decide) 2 0 w
  have c₀ : z₂.val 0 2 = 0 :=
    single_left (Terms (patches U) G) (by decide) 0 2 (embed U G 2 c)
  have c₁ : z₂.val 1 1 = 0 :=
    single_left (Terms (patches U) G) (by decide) 0 1 (embed U G 2 c)
  have c₂ : z₂.val 2 0 = embed U G 2 c := single_same (Terms (patches U) G) 2 0 (embed U G 2 c)
  have d₀ : K.d u 0 2 = 0 + (-1 : ℤ) ^ 0 • differential (patches U) G 1 0 (u 0 1) := rfl
  have d₁ : K.d u 1 1 = coboundary (patches U) G 1 0 (u 0 1) +
    (-1 : ℤ) ^ 1 • differential (patches U) G 0 1 (u 1 0) := rfl
  have d₂ : K.d u 2 0 = coboundary (patches U) G 0 1 (u 1 0) + 0 := rfl
  rw [d₀, a₀, c₀, zero_add, pow_zero, one_smul, sub_zero] at e₀
  rw [d₁, a₁, c₁, pow_one, neg_one_smul, sub_zero, ← sub_eq_add_neg, sub_eq_zero] at e₁
  rw [d₂, a₂, c₂, add_zero, zero_sub] at e₂
  exact ⟨u 0 1, u 1 0, e₀.symm, e₁, e₂⟩

end ComplexGeometry.CechSingular

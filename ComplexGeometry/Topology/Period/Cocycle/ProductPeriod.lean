module

public import ComplexGeometry.Topology.Homology.DegreeOne.Hurewicz
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product

/-!
# Testing periods on the slices of a product with a simply connected space
-/

public section

open Function Set

namespace ComplexGeometry

variable {R : Type*} [AddCommGroup R]

variable {U A B : Type*} [TopologicalSpace U] [TopologicalSpace A]
  [TopologicalSpace B] [SimplyConnectedSpace B] {V : Set U}

theorem period_zero_of_product (e : A × B ≃ₜ V) (L : FirstHomology U →+ R)
    (h : ∀ b : B, let f : C(A, U) :=
        ⟨fun a ↦ (e (a, b)).val, continuous_subtypeVal.comp
          (e.continuous.comp (continuous_id.prodMk continuous_const))⟩
      ∀ x : A, ∀ a : FundamentalGroup A x,
        L (hurewicz (f x) (FundamentalGroup.map f x a)).toAdd = 0)
    (x : U) (γ : Path x x) (hγ : ∀ s, γ s ∈ V) :
    L (hurewicz x (.of (.mk γ))).toAdd = 0 := by
  have hx : x ∈ V := by simpa using hγ 0
  let xV : V := ⟨x, hx⟩
  obtain ⟨⟨a, b⟩, hab⟩ := e.surjective xV
  have hab' : (e (a, b)).val = x := congrArg Subtype.val hab
  subst x
  let ρ : Path (e (a, b)) (e (a, b)) :=
    { toFun := fun t => ⟨γ t, hγ t⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := by apply Subtype.ext; exact γ.source
      target' := by apply Subtype.ext; exact γ.target }
  let P : Path (a, b) (a, b) := (ρ.map e.symm.continuous).cast
    (e.symm_apply_apply (a, b)).symm (e.symm_apply_apply (a, b)).symm
  let P₁ : Path a a := P.map continuous_fst
  let P₂ : Path b b := P.map continuous_snd
  obtain ⟨H₂⟩ := SimplyConnectedSpace.paths_homotopic P₂ (Path.refl b)
  have hP : P.Homotopic (P₁.prod (Path.refl b)) := by
    have hh := Path.Homotopic.prodHomotopy (Path.Homotopy.refl P₁) H₂
    have hP' : P₁.prod P₂ = P := by ext t <;> rfl
    rw [hP'] at hh
    exact ⟨hh⟩
  let f : C(A, U) := ⟨fun a => (e (a, b)).val,
    continuous_subtypeVal.comp (e.continuous.comp (continuous_id.prodMk continuous_const))⟩
  let j : C(A × B, U) := ⟨fun z => (e z).val, continuous_subtypeVal.comp e.continuous⟩
  have hhom := hP.map j
  have hγeq : P.map j.continuous = γ := by
    ext t
    change (e (e.symm (ρ t))).val = γ t
    rw [e.apply_symm_apply]
    rfl
  have heq : (P₁.prod (Path.refl b)).map j.continuous = P₁.map f.continuous := by
    ext t
    rfl
  rw [hγeq, heq] at hhom
  have hloop : (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.map f a (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk P₁)) := by
    apply congrArg FundamentalGroup.fromPath
    change Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.mk (P₁.map f.continuous)
    exact Quotient.sound hhom
  change L (hurewicz (f a) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toAdd = 0
  rw [hloop]
  exact h b a _

end ComplexGeometry

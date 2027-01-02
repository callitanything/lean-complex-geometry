module

import ComplexGeometry.Manifold.Covering.Lift.LocalLift
public import ComplexGeometry.LineBundle.Projection.FrameSheaf
public import ComplexGeometry.LineBundle.Root.Action
public import ComplexGeometry.LineBundle.Root.Local

/-!
# Direct image of functions on the whole root covering
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.Root

open CategoryTheory CategoryTheory.Limits

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {L : LineCocycle E M ι} {n : ℕ}
  {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

theorem isLocalDiffeomorph_smul (g : rootsOfUnity n ℂ) :
    IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (fun x : L.Root s hn hs ↦ g • x) :=
  isLocalDiffeomorph_of_lift (isLocalDiffeomorph_base (s := s) (hn := hn) (hs := hs))
    isLocalDiffeomorph_base (continuous_const_smul g) (funext (base_smul g))

/-- No choice of a connected component or assumption on the minimal exponent. -/
def directImageFrameIso :
    (holomorphicPushforward (isLocalDiffeomorph_base (s := s) (hn := hn) (hs := hs)).contMDiff).obj
      (trivial E (L.Root s hn hs)).moduleSheaf ≅
    ⨁ fun i : Fin (Nat.card (rootsOfUnity n ℂ)) ↦ (L.power (-(i.val : ℤ))).moduleSheaf := by
  let : NeZero n := ⟨hn.ne'⟩
  exact frameDirectImageIso (L := L) (A := fun g : rootsOfUnity n ℂ ↦ (g • ·))
    (χ := (rootsOfUnity n ℂ).subtype) isLocalDiffeomorph_base tautological value_ne_zero
    (fun g ↦ funext (base_smul g)) value_smul surjective_base
    (fun _ _ h ↦ (existsUnique_smul h).exists)
    (fun g ↦ (isLocalDiffeomorph_smul g).contMDiff)
    (fun x ↦ one_smul _ x) (fun g h x ↦ mul_smul g h x) Subtype.val_injective

end ComplexGeometry.LineCocycle.Root

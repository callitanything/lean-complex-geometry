module

public import ComplexGeometry.Curve.SerreDuality.Basic
public import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
import ComplexGeometry.Curve.Divisor.DivisorMultiplier
import ComplexGeometry.Curve.Divisor.DivisorCechMultiplier
import ComplexGeometry.Curve.Divisor.Dual.DivisorDualMultiplier

/-!
# Intrinsic Serre duality and the trace on a compact connected curve

Every map of divisor lines has a meromorphic multiplier, including a
map that vanishes identically. Its two actions on cohomology and on
differentials are adjoint for the residue pairing.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module CurveDivisor

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [T2Space B] [ConnectedSpace B] {ι : Type*} {κ : Type*}
  {L : LineCocycle ℂ B ι} {N : LineCocycle ℂ B κ}

theorem serreDualityOfIso_naturality (D E : Function.locallyFinsupp B ℤ)
    (e : (line D).Iso L) (i : (line E).Iso N)
    (a : L.Hom N) (b : N.Hom (canonicalLine ℂ B)) (ξ : L.cohomology 1) :
    serreDualityOfIso E i b (moduleCohomologyMap 1 a.moduleMap ξ) =
      serreDualityOfIso D e (b.comp a) ξ := by
  obtain ⟨f, ⟨hf, hfa⟩, _⟩ :=
    existsUnique_meromorphic_multiplier D E (i.symm.hom.comp (a.comp e.hom))
  have hf' : ∀ x, ((toWeil D x - toWeil E x : ℤ) : WithTop ℤ) ≤
      TauCeti.RiemannSurface.MeromorphicFunction.order x f := by
    simpa only [toWeil_apply] using hf
  have hf'' : ∀ x, (((-toWeil E) x - (-toWeil D) x : ℤ) : WithTop ℤ) ≤
      TauCeti.RiemannSurface.MeromorphicFunction.order x f := by
    simpa only [neg_apply, neg_sub_neg] using hf'
  obtain ⟨η, rfl⟩ := (differentialSectionsEquivHomOfIso E i).surjective b
  obtain ⟨ζ, rfl⟩ := (divisorCechEquivOfIso D e 1).surjective ξ
  rw [← divisorCechEquivOfIso_naturality D E f hf' e i a hfa 1 ζ,
    serreDualityOfIso_apply,
    ← differentialSectionsEquivHomOfIso_naturality D E f hf'' e i a hfa η,
    serreDualityOfIso_apply]
  exact TauCeti.RiemannSurface.serreDualityPairing_divisorCechCohomologyMeromorphicMul f hf' ζ η

/-- The residue pairing does not depend on the presentation by a divisor. -/
theorem serreDuality_eq_of_iso (D : Function.locallyFinsupp B ℤ) (e : (line D).Iso L) :
    L.serreDuality = serreDualityOfIso D e := by
  obtain ⟨E, i, hi⟩ := L.exists_serreDualityOfIso
  rw [hi]
  ext b ξ
  have h := serreDualityOfIso_naturality E D i e (Hom.identity L) b ξ
  have hb : b.comp (Hom.identity L) = b := by
    apply Subtype.ext
    funext x
    simp [Hom.comp_apply]
  rw [Hom.moduleMap_identity, moduleCohomologyMap_id, hb] at h
  exact h.symm

theorem serreDuality_naturality (a : L.Hom N) (b : N.Hom (canonicalLine ℂ B))
    (ξ : L.cohomology 1) :
    N.serreDuality b (moduleCohomologyMap 1 a.moduleMap ξ) =
      L.serreDuality (b.comp a) ξ := by
  obtain ⟨D, e, he⟩ := L.exists_serreDualityOfIso
  obtain ⟨E, i, hi⟩ := N.exists_serreDualityOfIso
  rw [he, hi]
  exact serreDualityOfIso_naturality D E e i a b ξ

/-- Residue trace of a first cohomology class of the canonical line. -/
def serreTrace (B : Type) [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    [CompactSpace B] [T2Space B] [ConnectedSpace B] :
    Module.Dual ℂ ((canonicalLine ℂ B).cohomology 1) :=
  (canonicalLine ℂ B).serreDuality (Hom.identity _)

theorem serreDuality_apply (a : L.Hom (canonicalLine ℂ B)) (ξ : L.cohomology 1) :
    L.serreDuality a ξ = serreTrace B (moduleCohomologyMap 1 a.moduleMap ξ) := by
  have h := serreDuality_naturality a (Hom.identity (canonicalLine ℂ B)) ξ
  have ha : (Hom.identity (canonicalLine ℂ B)).comp a = a := by
    apply Subtype.ext
    funext x
    simp [Hom.comp_apply]
  rw [ha] at h
  exact h.symm

end ComplexGeometry.LineCocycle

module

public import ComplexGeometry.Surface.Intersection.Pairing.FiniteDegree
public import ComplexGeometry.LineBundle.Canonical.JacobianModels
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare

/-!
# Canonical squares under biholomorphisms and finite unramified covers
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

open scoped TauCeti.ComplexManifold

variable {E F X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]
  [T2Space X] [T2Space Y] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  (hE : finrank ℂ E = 2) (hF : finrank ℂ F = 2)
  [CompactSpace X] [CompactSpace Y]
  {p : X → Y}

/-- The identity of canonical squares needs neither connectedness nor any
identification of the model spaces in its statement. -/
theorem canonicalSquare_diffeomorph (φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,F)⟯ Y) :
    canonicalSquare X hE = canonicalSquare Y hF := by
  let e : F ≃ₗ[ℂ] E := LinearEquiv.ofFinrankEq _ _ (hF.trans hE.symm)
  have h := jacobianIsoOfEquiv e φ.isLocalDiffeomorph
  rw [canonicalSquare, canonicalSquare, ← h.intersectionNumber_left, ← h.intersectionNumber_right]
  exact intersectionNumber_pullback_diffeomorph hE hF φ _ _

variable [ConnectedSpace Y]

theorem canonicalSquare_of_localDiffeomorph (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
    {n : ℕ} (hn : 0 < n) (hc : ∀ y, Nat.card {x : X // p x = y} = n) :
    canonicalSquare X hE = n * canonicalSquare Y hF := by
  let e : F ≃ₗ[ℂ] E := LinearEquiv.ofFinrankEq _ _ (hF.trans hE.symm)
  have h := jacobianIsoOfEquiv e hp
  rw [canonicalSquare, canonicalSquare, ← h.intersectionNumber_left, ← h.intersectionNumber_right]
  exact intersectionNumber_pullback_of_localDiffeomorph hE hF hp hn hc _ _

end ComplexGeometry

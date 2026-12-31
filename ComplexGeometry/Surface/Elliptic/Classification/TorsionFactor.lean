module

public import ComplexGeometry.Surface.Elliptic.Classification.FiberTorsionGenus
public import ComplexGeometry.Surface.Classification.EllipticSurfaceClasses
public import ComplexGeometry.Fibration.Stein.Factorization

/-!
# Surjections onto curves from surfaces of finite canonical order
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [ConnectedSpace B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (d : finrank ℂ E = 2) (ho : 0 < canonicalOrder E X)

include hp d ho

theorem isEllipticFibration_of_canonicalOrder_pos (hc : ∀ b, IsConnected (p ⁻¹' {b})) :
    IsEllipticFibration E p := by
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,d])
  exact ⟨hp,hp.continuous.isProperMap,inferInstance,hc,e,
    genus_regularFiber_eq_one_of_canonicalOrder_pos hp ho hc e⟩

/-- The connected factor gives an elliptic fibration even when the
original map has disconnected fibers. -/
theorem isEllipticSurface_of_canonicalOrder_pos (hs : Surjective p) :
    IsEllipticSurface E X := by
  let := ChartedSpace.secondCountable_of_sigmaCompact E X
  let := infinite_curve B
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,d])
  obtain ⟨C,t,c,m,hT,hC,hn,q,_,hq,_,_,_,_,_,_,hc,_⟩ :=
    exists_stein_factorization_curve hp hp.continuous.isProperMap hs e
  exact (isEllipticFibration_of_canonicalOrder_pos hq d ho hc).ellipticSurface

end ComplexGeometry

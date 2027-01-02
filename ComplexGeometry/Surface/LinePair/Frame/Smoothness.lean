module

public import ComplexGeometry.Surface.LinePair.Frame.Columns
import ComplexGeometry.Surface.LinePair.Frame.SquareFrame

/-!
# Smooth coordinates of the frame and its inverse
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology Bundle TauCeti ComplexGeometry Module
open scoped ContDiff Manifold TauCeti.ComplexManifold
open ComplexGeometry.Singular
namespace ComplexGeometry.SurfaceAnalysis
variable {E X : Type} {ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [ConnectedSpace X] (h : finrank ℂ E = 2) (L : LineCocycle E X ι)
attribute [local instance low] VectorBundleCore.moduleFiberRestrictScalars
attribute [local instance] VectorBundleCore.scalarTowerFiberRestrictScalars
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 320
set_option synthInstance.maxHeartbeats 290000
set_option backward.isDefEq.respectTransparency false

open scoped Bundle Topology
open Filter Set

attribute [local instance] realPair diffPair

omit [FiniteDimensional ℂ E] [T2Space X] [IsManifold 𝓘(ℂ, E) ∞ X] [CompactSpace X] [ConnectedSpace X] in
theorem coord₂_sum (x y : X) (s t : P L y) (z : ℂ × ℂ) :
    coord₂ L x y (z.1 • s + z.2 • t) =
    z.1 • coord₂ L x y s + z.2 • coord₂ L x y t := by
  let a := L.factor (L.indexAt y) (L.indexAt x) y
  have ev (v : P L y) :
      coord₂ L x y v = (a * (val₂ L v).1, a ^ (-1 : ℤ) * (val₂ L v).2) := rfl
  rw [ev,ev,ev]
  change (a * (z.1 * (val₂ L s).1 + z.2 * (val₂ L t).1),
    a ^ (-1 : ℤ) * (z.1 * (val₂ L s).2 + z.2 * (val₂ L t).2)) = _
  ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_add,Prod.snd_add] <;> ring

omit [FiniteDimensional ℂ E] [T2Space X] [IsManifold 𝓘(ℂ, E) ∞ X] [CompactSpace X] [ConnectedSpace X] in
theorem frame_smooth (s t : ContMDiffSection 𝓘(ℝ,E) (ℂ × ℂ) ∞ (P L))
    (hd : ∀ x, det₂ (val₂ L (s x)) (val₂ L (t x)) = 1)
    (z : X → ℂ × ℂ) (hz : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ × ℂ) ∞ z) :
    ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,ℂ × ℂ)) ∞
      (fun x ↦ (⟨x, frameEquiv L (s x) (t x) (hd x) (z x)⟩ : TotalSpace (ℂ × ℂ) (P L))) := by
  intro x
  apply (contMDiffAt_section_iff x).mpr
  have hs (u : ContMDiffSection 𝓘(ℝ,E) (ℂ × ℂ) ∞ (P L)) :
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ × ℂ) ∞ (fun y ↦ coord₂ L x y (u y)) x :=
    (contMDiffAt_section_iff x).mp (u.contMDiff x)
  have hu : ContDiff ℝ ∞ (fun w : (ℂ × ℂ) × (ℂ × ℂ) × (ℂ × ℂ) ↦
      w.1.1 • w.2.1 + w.1.2 • w.2.2) := by fun_prop
  refine (hu.contMDiff.contMDiffAt.comp x
    ((hz x).prodMk_space ((hs s).prodMk_space (hs t)))).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun y ↦ (coord₂_sum L x y (s y) (t y) (z y))

omit [FiniteDimensional ℂ E] [T2Space X] [IsManifold 𝓘(ℂ, E) ∞ X] [CompactSpace X] [ConnectedSpace X] in
theorem frame_symm_smooth (s t : ContMDiffSection 𝓘(ℝ,E) (ℂ × ℂ) ∞ (P L))
    (hd : ∀ x, det₂ (val₂ L (s x)) (val₂ L (t x)) = 1)
    (v : ContMDiffSection 𝓘(ℝ,E) (ℂ × ℂ) ∞ (P L)) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ × ℂ) ∞
      (fun x ↦ (frameEquiv L (s x) (t x) (hd x)).symm (v x)) := by
  intro x
  exact ((smooth_det L v t) x).prodMk_space ((smooth_det L s v) x)

end ComplexGeometry.SurfaceAnalysis

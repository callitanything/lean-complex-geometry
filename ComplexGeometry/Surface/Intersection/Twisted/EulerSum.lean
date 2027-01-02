module

public import ComplexGeometry.Surface.Intersection.Twisted.FiberMaps
public import ComplexGeometry.Surface.Intersection.Twisted.Avoidance
public import ComplexGeometry.Surface.Intersection.Twisted.TotalMaps
public import TauCeti.Topology.VectorBundle.Orientation.Complex.DisjointZeros
public import TauCeti.Geometry.Manifold.IsManifold.Basic
import ComplexGeometry.Surface.Intersection.Twisted.Complement
import ComplexGeometry.Surface.Intersection.Twisted.Evaluation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import ComplexGeometry.Manifold.Topology.ComplexEulerNumber

/-!
# Euler classes of two bundles with disjoint zero sets
-/

public noncomputable section

open Function Filter Metric Module Set TauCeti Topology
open scoped Manifold ContDiff
namespace ComplexGeometry.SurfaceIndex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ}

variable {X ι : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (L : LineCocycle E X ι)
open Bundle TopologicalSpace

open scoped Bundle TauCeti.ComplexManifold

attribute [local instance low] VectorBundleCore.moduleFiberRestrictScalars
attribute [local instance] VectorBundleCore.scalarTowerFiberRestrictScalars
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 300
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

variable [CompactSpace X] [T2Space X]

/-- Split the tangent Euler class using a section nonzero at the finite degeneracy set. -/
theorem euler_add (d : finrank ℂ E = 2) (V : X → E)
    (hv : InCore (vectorCore L) V) (hfin : {x | V x = 0}.Finite) :
    complexEulerClass E (TangentSpace 𝓘(ℂ,E) : X → Type) (r := 1) d =
      complexEulerClass (ℂ × ℂ) (twoLines L) (r := 1) (by simp [finrank_prod]) +
      complexEulerClass E (vectorCore L).Fiber (r := 1) d := by
  let e := LinearEquiv.ofFinrankEq (R := ℂ) (M := E) (M' := ℂ × ℂ)
    (by simp [d, finrank_prod])
  obtain ⟨s,hs,hn⟩ := avoid_finite L hfin
  obtain ⟨W,hw,hd⟩ := exists_complement L e V hv
  choose f hf using fun x ↦ exists_pair_map e (V x) (W x)
  choose g hg using fun x ↦ exists_scalar_map (E := E) (s x)
  have hD : Disjoint {x | s x = 0} {x | V x = 0} :=
    Set.disjoint_left.mpr (fun x hx hy ↦ hn x hy hx)
  refine complexEulerClass_eq_add_of_disjoint (r := 1)
    (F₁ := ℂ × ℂ) (E₁ := twoLines L) (by simp [finrank_prod])
    (F₂ := E) (E₂ := (vectorCore L).Fiber) d
    (F₃ := E) (E₃ := TangentSpace 𝓘(ℂ,E)) d
    (closed_line_zero L hs) hfin.isClosed hD
    (s₁ := fun x ↦ (s x,0)) (continuous_pair_section L hs) ?_
    (s₂ := fun x ↦ V x) ((inCore_iff _ V).mp hv) (fun _ h ↦ h)
    (s₃ := fun x ↦ s x • V x) (continuous_evaluation L hs hv)
    (φ₁ := fun x ↦ f x) ?_ ?_ (φ₂ := fun x ↦ g x) ?_ ?_
  · intro x hx h
    exact hx (congrArg Prod.fst h)
  · refine (continuous_sum L hv hw).continuousOn.congr fun v hv' ↦ ?_
    exact congrArg (TotalSpace.mk' E v.proj) (hf v.proj (hd v.proj hv') (coeff L v.snd))
  · intro x hx
    exact (hf x (hd x hx) (s x,0)).trans (by simp)
  · refine (continuous_scaling L hs).continuousOn.congr fun v hv' ↦ ?_
    exact congrArg (TotalSpace.mk' E v.proj) (hg v.proj hv' v.snd)
  · exact fun x hx ↦ hg x hx _

end ComplexGeometry.SurfaceIndex

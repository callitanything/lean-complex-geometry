module

import ComplexGeometry.Manifold.DifferentialForm.ComplexPrimitive.Local
import ComplexGeometry.Manifold.DifferentialForm.ComplexPrimitive.Transitions
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Analysis.Calculus.DifferentialForm.Basic
public import TauCeti.Geometry.Manifold.DeRham.Basic
import ComplexGeometry.Manifold.OneForm.Integral.RealRestriction
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Period.Pointwise.Trace
public import ComplexGeometry.Surface.Period.Potential.CauchyRiemann
public import TauCeti.Geometry.Manifold.Complex.Orientation
import ComplexGeometry.Surface.Period.Potential.Splitting

/-!
# A global primitive from holomorphic differences
-/

@[expose] public noncomputable section

open TopologicalSpace ComplexGeometry Complex Filter Function Set TauCeti ContinuousAlternatingMap
open scoped Topology ContDiff Manifold TauCeti.ComplexManifold
open ComplexGeometry.SurfaceAnalysis.Pointwise ComplexGeometry.SurfaceAnalysis.Potentials
namespace ComplexGeometry.SurfaceAnalysis.Primitive
set_option maxHeartbeats 1340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V]
set_option Elab.async false
local notation "J" => 𝓘(ℝ,E)

theorem defect_sub_holomorphic {U : Set M} (hU : IsOpen U) {f g : M → ℂ}
    (hf : ∀ x ∈ U, ContMDiffAt J 𝓘(ℝ,ℂ) ∞ f x)
    (hg : ∀ x ∈ U, ContMDiffAt J 𝓘(ℝ,ℂ) ∞ g x)
    (he : ∀ x ∈ U, defect E f x = defect E g x) :
    ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ (f-g) U := by
  have hm : MDifferentiableOn 𝓘(ℂ,E) 𝓘(ℂ) (f-g) U := by
    intro x hx
    apply MDifferentiableAt.mdifferentiableWithinAt
    apply mdifferentiable_of_zero (f:=f-g) ((hf x hx).sub (hg x hx))
    rw [defect_sub (hf x hx) (hg x hx), he x hx, sub_self]
  exact hm.contMDiffOn hU

variable {η : SmoothForm 𝓘(ℝ,E) M ℝ 1}

theorem exists_global [Subsingleton (holomorphicCohomology E M 1)]
    (hi : ∀ x, Invariant (E:=E) (mextDeriv η.val x)) :
    ∃ u : M → ℂ, ContMDiff J 𝓘(ℝ,ℂ) ∞ u ∧ ∀ x (v : E), defect E u x v = -(η.val x ![v]) := by
  classical
  choose a ha using fun x ↦ exists_local hi x
  have hopen (x : M) : ∃ U : Opens M, x ∈ U ∧ ∀ y ∈ U, ContMDiffAt J 𝓘(ℝ,ℂ) ∞ (a x) y ∧
        ∀ v : E, defect E (a x) y v = -(η.val y ![v]) := by
    obtain ⟨s,hsub,hs,hx⟩ := mem_nhds_iff.mp (ha x)
    exact ⟨⟨s,hs⟩,hx,fun y hy ↦ hsub hy⟩
  choose U hmem hder using hopen
  let c : Transitions E M :=
    { U := U, mem := hmem, log := fun i j ↦ a j - a i
      regular := fun i j ↦ defect_sub_holomorphic ((U i).isOpen.inter (U j).isOpen)
        (fun x hx ↦ (hder j x hx.2).1) (fun x hx ↦ (hder i x hx.1).1)
        (fun x hx ↦ funext fun v ↦ ((hder j x hx.2).2 v).trans ((hder i x hx.1).2 v).symm)
      add := by intros; simp only [Pi.sub_apply]; ring }
  obtain ⟨b,hb,hba⟩ := c.split
  let u (y : M) := a y y - b y y
  have hloc (x : M) : u =ᶠ[𝓝 x] a x - b x := by
    filter_upwards [(U x).isOpen.mem_nhds (hmem x)] with y hy
    change a y y - b y y = a x y - b x y
    have h : b y y - b x y = a y y - a x y := hba x y y hy (hmem y)
    linear_combination -h
  have hs (x : M) := (hder x x (hmem x)).1
  have hc (x : M) : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (b x) x :=
    (hb x x (hmem x)).contMDiffAt ((U x).isOpen.mem_nhds (hmem x))
  refine ⟨u, fun x ↦ ((hs x).sub (contMDiffAt_real (hc x))).congr_of_eventuallyEq (hloc x),?_⟩
  intro x v
  have hh : defect E u x = defect E (a x-b x) x := by
    unfold defect
    rw [(hloc x).mfderiv_eq]
    rfl
  rw [hh, defect_sub (hs x) (contMDiffAt_real (hc x)), defect_zero (hc x), sub_zero]
  exact (hder x x (hmem x)).2 v

end ComplexGeometry.SurfaceAnalysis.Primitive

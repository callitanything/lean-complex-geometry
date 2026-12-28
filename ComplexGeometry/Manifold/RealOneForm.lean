module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Real one-forms and local primitives

Forms are actual continuous linear functionals on the tangent spaces.
The local primitive equations are imposed on open neighbourhoods.
-/

@[expose] public noncomputable section

open Function Filter Set IsManifold
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

/-- No regularity is imposed on the dependence on the base point here. -/
abbrev RealOneForm (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  ∀ x : M, TangentSpace 𝓘(ℝ,E) x →L[ℝ] ℝ

namespace RealOneForm

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] {x : M} {α η : RealOneForm E M}
  {u v : M → ℝ}

/-- A smooth germ representing a potential of a given form. -/
def HasPrimitiveAt (α : RealOneForm E M) (u : M → ℝ) (x : M) : Prop :=
  ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ) ∞ u y ∧ mvfderiv 𝓘(ℝ,E) u y = α y

def LocallyExact (α : RealOneForm E M) : Prop := ∀ x, ∃ u, α.HasPrimitiveAt u x

def Exact (α : RealOneForm E M) : Prop :=
  ∃ u : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ u ∧ mvfderiv 𝓘(ℝ,E) u = α

theorem Exact.locallyExact (h : α.Exact) : α.LocallyExact := by
  obtain ⟨u,hu,rfl⟩ := h
  exact fun x ↦ ⟨u,Eventually.of_forall fun y ↦ ⟨hu y,rfl⟩⟩

theorem mvfderiv_congr (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (h : u =ᶠ[𝓝 x] v) : mvfderiv 𝓘(ℝ,E) u x = mvfderiv 𝓘(ℝ,E) v x := by
  exact h.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ))

theorem deriv_eq_of_const_add {f g : M → ℝ} {x : M} {r : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ) ∞ f x)
    (he : ∀ᶠ y in 𝓝 x, g y = r + f y) :
    mvfderiv 𝓘(ℝ,E) g x = mvfderiv 𝓘(ℝ,E) f x := by
  have hg : g =ᶠ[𝓝 x] (fun _ ↦ r) + f := he
  rw [RealOneForm.mvfderiv_congr E hg,
    mvfderiv_add mdifferentiableAt_const (hf.mdifferentiableAt (by simp)),mvfderiv_const,zero_add]

namespace HasPrimitiveAt

theorem smooth (h : α.HasPrimitiveAt u x) : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ) ∞ u x :=
  h.self_of_nhds.1

theorem deriv (h : α.HasPrimitiveAt u x) : mvfderiv 𝓘(ℝ,E) u x = α x :=
  h.self_of_nhds.2

theorem eventually (h : α.HasPrimitiveAt u x) : ∀ᶠ y in 𝓝 x, α.HasPrimitiveAt u y :=
  eventually_eventually_nhds.mpr h

theorem congr (h : α.HasPrimitiveAt u x) (he : u =ᶠ[𝓝 x] v) : α.HasPrimitiveAt v x := by
  filter_upwards [h.eventually,eventually_eventually_nhds.mpr he] with y hy he'
  exact ⟨hy.smooth.congr_of_eventuallyEq (EventuallyEq.symm he'),
    (mvfderiv_congr E (EventuallyEq.symm he')).trans hy.deriv⟩

theorem add (h : α.HasPrimitiveAt u x) (k : η.HasPrimitiveAt v x) :
    (α + η).HasPrimitiveAt (u + v) x := by
  filter_upwards [h.eventually,k.eventually] with y hy ky
  refine ⟨hy.smooth.add ky.smooth,?_⟩
  rw [mvfderiv_add (hy.smooth.mdifferentiableAt (by simp)) (ky.smooth.mdifferentiableAt (by simp)),
    hy.deriv,ky.deriv]
  rfl

theorem sub (h : α.HasPrimitiveAt u x) (k : η.HasPrimitiveAt v x) :
    (α - η).HasPrimitiveAt (u - v) x := by
  filter_upwards [h.eventually,k.eventually] with y hy ky
  refine ⟨hy.smooth.sub ky.smooth,?_⟩
  rw [mvfderiv_sub (hy.smooth.mdifferentiableAt (by simp)) (ky.smooth.mdifferentiableAt (by simp)),
    hy.deriv,ky.deriv]
  rfl

theorem smul (h : α.HasPrimitiveAt u x) (r : ℝ) : (r • α).HasPrimitiveAt (r • u) x := by
  filter_upwards [h.eventually] with y hy
  have hc : ContDiff ℝ ∞ (fun z : ℝ ↦ r * z) := contDiff_const.mul contDiff_id
  refine ⟨hc.contMDiff.contMDiffAt.comp y hy.smooth,?_⟩
  rw [mvfderiv_const_smul,hy.deriv]
  rfl

theorem const_add (h : α.HasPrimitiveAt u x) (r : ℝ) :
    α.HasPrimitiveAt (fun y ↦ r + u y) x := by
  have hc : (0 : RealOneForm E M).HasPrimitiveAt (fun _ ↦ r) x :=
    Eventually.of_forall fun _ ↦ ⟨contMDiffAt_const,mvfderiv_const r⟩
  have hh := hc.add h
  rw [zero_add] at hh
  exact hh

end HasPrimitiveAt

end RealOneForm

end ComplexGeometry

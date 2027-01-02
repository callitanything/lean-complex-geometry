module

import ComplexGeometry.Manifold.Topology.LocalIndex.DiscCount
import ComplexGeometry.Manifold.Topology.LocalIndex.FrameEstimate
import ComplexGeometry.Manifold.Topology.LocalIndex.Slice
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Holomorphic
public import TauCeti.Analysis.Complex.IsolatedZero
public import Mathlib.Analysis.Analytic.Order

/-!
# The local index with a fixed frame
-/

public noncomputable section

open Filter Function Metric Module Set TauCeti Topology
namespace ComplexGeometry

namespace SurfaceIndex

open scoped ENat

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {x : E} {u : E → ℂ × ℂ} {g : ℂ → ℂ} {A : ℂ × ℂ →L[ℂ] E}

variable [FiniteDimensional ℂ E] {m n : ℕ}

theorem exists_coordinate_neighborhood (hu : AnalyticAt ℂ u x) (hu₀ : u x = 0)
    (hd : Bijective (fderiv ℂ u x)) :
    ∃ U ∈ 𝓝 x, InjOn u U ∧ ∀ B ∈ 𝓝 x, u '' B ∈ 𝓝 0 := by
  let := FiniteDimensional.completeSpace ℂ E
  let L := (LinearEquiv.ofBijective (fderiv ℂ u x).toLinearMap hd).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt u (L : E →L[ℂ] ℂ × ℂ) x := hu.hasStrictFDerivAt
  let e := hs.toOpenPartialHomeomorph u
  have hx : x ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  refine ⟨e.source, e.open_source.mem_nhds hx, e.injOn, fun B hB ↦ ?_⟩
  rw [← hu₀]
  exact e.image_mem_nhds hx hB

theorem localIndex_fixed (o : HomologicalOrientation E E n) (hE : finrank ℝ E = n)
    (hA : Injective A) (hu : AnalyticAt ℂ u x) (hu₀ : u x = 0)
    (hd : Bijective (fderiv ℂ u x)) (hg : AnalyticAt ℂ g 0) (hg₀ : g 0 = 0)
    (hm : analyticOrderAt g 0 = (m : ℕ∞)) {f : C(E, E)}
    (hf : ⇑f =ᶠ[𝓝 x] fun t ↦ A (g (u t).1, (u t).2)) :
    o.localIndex o f x = m := by
  obtain ⟨R, hR, hi, ha, hc⟩ := exists_disc_count hg hg₀ hm
  obtain ⟨U, hU, hj, ho⟩ := exists_coordinate_neighborhood hu hu₀ hd
  have hA₀ : A (0, 0) = 0 := map_zero A
  have hx : f x = 0 := by
    rw [hf.eq_of_nhds, hu₀]
    simp [hg₀, hA₀]
  have hfst : ∀ᶠ t in 𝓝 x, (u t).1 ∈ ball 0 R :=
    hu.continuousAt.fst.eventually (by simp only [hu₀]; exact ball_mem_nhds (0 : ℂ) hR)
  have hnear : ∀ᶠ t in 𝓝 x, t ∈ U ∧ (u t).1 ∈ ball 0 R ∧
      DifferentiableAt ℂ u t ∧ Injective (fderiv ℂ u t) ∧
      ⇑f =ᶠ[𝓝 t] fun z ↦ A (g (u z).1, (u z).2) := by
    filter_upwards [hU, hfst, hu.eventually_analyticAt, eventually_injective hu hd,
      hf.eventuallyEq_nhds] with t ht h₁ h₂ h₃ h₄
    exact ⟨ht, h₁, h₂.differentiableAt, h₃, h₄⟩
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hnear
  have hiso (t : E) (ht : t ∈ closedBall x r) (he : f t = f x) : t = x := by
    obtain ⟨htU, htR, -, -, hf'⟩ := hb ht
    have h : (g (u t).1, (u t).2) = 0 :=
      hA (hf'.eq_of_nhds.symm.trans (he.trans (hx.trans (map_zero _).symm)))
    have h₂ := congrArg Prod.snd h
    exact hj htU (mem_of_mem_nhds hU) ((Prod.ext (x := u t) (y := 0) (hi _ htR (congrArg Prod.fst h))
      h₂).trans hu₀.symm)
  obtain ⟨δ, hδ, hδ'⟩ := exists_pos_le_norm_of_mem_sphere
    (a := x) (ρ := r) (f := fun t ↦ f t - f x)
    (f.continuous.continuousOn.sub continuousOn_const) (fun t ht ↦ sub_ne_zero.mpr
      (fun h ↦ ne_of_mem_sphere ht hr.ne' (hiso t (sphere_subset_closedBall ht) h)))
  let s : Set ℂ := {z | (z, 0) ∈ u '' ball x r}
  have hs : s ∈ 𝓝 0 :=
    (continuousAt_id.prodMk_nhds continuousAt_const) (ho _ (ball_mem_nhds x hr))
  have hsR : s ⊆ ball 0 R := by
    rintro z ⟨t, ht, he⟩
    have h := (hb (ball_subset_closedBall ht)).2.1
    rwa [he] at h
  have hy : ∀ᶠ w : ℂ in 𝓝 0, ‖A (w, 0) - f x‖ < δ := by
    have hh : ContinuousAt (fun w : ℂ ↦ ‖A (w, 0) - f x‖) 0 := by fun_prop
    exact hh.eventually_lt continuousAt_const (by simpa [hx, hA₀] using hδ)
  obtain ⟨w, ⟨hcw, hw⟩, hwne⟩ := (((hc s hs hsR).and
    (eventually_nhdsWithin_of_eventually_nhds hy)).and self_mem_nhdsWithin).exists
  have hdw (t : E) (ht : t ∈ ball x r) (he : f t = A (w, 0)) :
      DifferentiableAt ℂ f t ∧ Injective (fderiv ℂ f t) := by
    obtain ⟨-, htR, hdu, hju, hf'⟩ := hb (ball_subset_closedBall ht)
    obtain ⟨hag, hng⟩ := ha _ htR
    refine slice_derivative hdu hju hag.differentiableAt (hng ?_) hA hf'
    intro h
    have heq : g (u t).1 = w := congrArg Prod.fst (hA (hf'.eq_of_nhds.symm.trans he))
    exact hwne (heq.symm.trans ((congrArg g h).trans hg₀))
  have hbij := slice_bijOn (f := f) (g := g) (B := ball x r)
    (hj.mono (fun t ht ↦ (hb (ball_subset_closedBall ht)).1)) hA
    (fun t ht ↦ (hb (ball_subset_closedBall ht)).2.2.2.2.eq_of_nhds) w
  rw [o.localIndex_eq_ncard_of_hasFDerivAt hE hr.le hδ'
    (fun t ht ↦ hiso t (ball_subset_closedBall ht)) hw (f' := fderiv ℂ f)
    (fun t ht he ↦ (hdw t ht he).1.hasFDerivAt) (fun t ht he ↦ (hdw t ht he).2),
    hbij.ncard_eq, hcw]

end SurfaceIndex
end ComplexGeometry

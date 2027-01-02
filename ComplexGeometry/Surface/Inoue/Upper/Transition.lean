module

import ComplexGeometry.Surface.Inoue.Upper.Family.Constancy
public import ComplexGeometry.Surface.Inoue.Upper.Family.FamilyCover
import ComplexGeometry.Manifold.Covering.UniversalComparison
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import ComplexGeometry.Topology.Homotopy.SimplyConnectedProduct
import ComplexGeometry.Surface.Kodaira.Shear.ShearLevel

/-!
# Transitions between two covering presentations over a curve
-/

public section

open Function Set Filter
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.IsUpperFamilyCover

open InouePlane

variable {B X E I : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace I] [ChartedSpace I X]
  {C : ModelWithCorners ℂ E I} {π : X → B} {p q : InouePlane × B → X}
  (hp : IsUpperFamilyCover C π p) (hq : IsUpperFamilyCover C π q)

local notation "J" => (ModelWithCorners.prod 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ))

include hp hq

theorem lift_over {F : InouePlane × B → InouePlane × B} (he : q ∘ F = p)
    (z : InouePlane × B) : (F z).2 = z.2 :=
  (hq.over _).symm.trans ((congrArg π (congrFun he z)).trans (hp.over z))

theorem lift_periods {F : InouePlane × B → InouePlane × B}
    (hF : Continuous F) (he : q ∘ F = p) (y : B) :
    ∃ H : Subgroup UpperAffine, UpperAffine.Expanding H ∧ ∀ g : H, ∃ a b : ℝ, 0 < a ∧
      ∀ x, (F (g • x, y)).1.val.1 = a * (F (x, y)).1.val.1 + b := by
  obtain ⟨H, hH, h⟩ := hp.orbits y
  obtain ⟨K, _, k⟩ := hq.orbits y
  refine ⟨H, hH, fun g ↦ ?_⟩
  let f : InouePlane → InouePlane := fun x ↦ (F (x, y)).1
  have hf : Continuous f := (hF.comp (continuous_id.prodMk continuous_const)).fst
  have hqf (x : InouePlane) : q (f x, y) = p (x, y) := by
    have hh : (f x, y) = F (x, y) := Prod.ext rfl (hp.lift_over hq he (x, y)).symm
    rw [hh]
    exact congrFun he _
  obtain ⟨l, hl⟩ := (k (f base) (f (g • base))).mp (by
    rw [hqf, hqf]
    exact (h _ _).mpr ⟨g, rfl⟩)
  have heq : (fun x : InouePlane ↦ (l • f x, y)) = fun x ↦ (f (g • x), y) := by
    apply hq.covering.eq_of_comp_eq
      (((continuous_const_smul l).comp hf).prodMk (continuous_const (y := y)))
      ((hf.comp (continuous_const_smul g)).prodMk (continuous_const (y := y))) _ base (Prod.ext hl rfl)
    funext x
    exact ((k (f x) _).mpr ⟨l, rfl⟩).symm.trans
      ((hqf x).trans (((h _ _).mpr ⟨g, rfl⟩).trans (hqf _).symm))
  exact ⟨l.val.a, l.val.b, l.val.pos, fun x ↦
    congrArg (fun z : InouePlane × B ↦ z.1.val.1) (congrFun heq x).symm⟩

variable [IsManifold 𝓘(ℂ, ℂ) ∞ B]

theorem affine_lift [ConnectedSpace B] {F : InouePlane × B → InouePlane × B}
    (hF : ContMDiff J J ∞ F) (hs : Surjective F) (he : q ∘ F = p) :
    ∃ c d : ℝ, 0 < c ∧ ∀ z, (F z).1.val.1 = c * z.1.val.1 + d := by
  have hu : ContMDiff J 𝓘(ℂ, ℂ) ∞ (fun z ↦ (F z).1.val.1) :=
    contDiff_fst.contMDiff.comp (contMDiff_subtypeVal.comp (contMDiff_fst.comp hF))
  apply horizontal_family hu (fun z ↦ (F z).1.property) (hp.lift_periods hq hF.continuous he)
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  let a := (F (base, b)).1
  let x : InouePlane := ⟨(a.val.1 + 1, 0), show 0 < (a.val.1 + 1).im by
    simpa only [Complex.add_im, Complex.one_im, add_zero, height] using height_pos a⟩
  obtain ⟨⟨y, t⟩, hy⟩ := hs (x, b)
  have ht : b = t := (congrArg Prod.snd hy).symm.trans (hp.lift_over hq he (y, t))
  subst t
  refine ⟨b, y, ?_⟩
  rw [hy]
  exact show a.val.1 + 1 ≠ a.val.1 by simp

variable [SimplyConnectedSpace B] [LocallyPathConnectedSpace B]

theorem exists_transition {x y : InouePlane × B} (h : p x = q y) :
    ∃ F : (InouePlane × B) ≃ₘ⟮J, J⟯ (InouePlane × B),
      F x = y ∧ q ∘ F = p ∧ ∃ c d : ℝ, 0 < c ∧ ∀ z, (F z).2 = z.2 ∧
        (F z).1.val.1 = c * z.1.val.1 + d := by
  let := simplyConnectedSpace_prod InouePlane B
  obtain ⟨F, ⟨hxy, he⟩, _⟩ := existsUnique_universal_diffeomorph
    hp.covering hq.covering hp.chart hq.chart h
  obtain ⟨c, d, hc, hf⟩ := hp.affine_lift hq F.contMDiff F.surjective he
  exact ⟨F, hxy, he, c, d, hc, fun z ↦ ⟨hp.lift_over hq he z, hf z⟩⟩

/-- Compare any two local lifts, without choosing global branches. -/
theorem affine_germ {Z : Type*} [TopologicalSpace Z] {u v : Z → InouePlane × B} {z : Z}
    (hu : ContinuousAt u z) (hv : ContinuousAt v z) (he : p ∘ u =ᶠ[𝓝 z] q ∘ v) :
    ∃ c d : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝 z, (v t).1.val.1 = c * (u t).1.val.1 + d := by
  obtain ⟨F, hxy, hF, c, d, hc, ha⟩ :=
    hp.exists_transition hq (show p (u z) = q (v z) from he.eq_of_nhds)
  obtain ⟨U, hU, hm, hinj⟩ := hq.covering.isLocalHomeomorph.isLocallyInjective (v z)
  have hn : U ∈ 𝓝 (F (u z)) := by rw [hxy]; exact hU.mem_nhds hm
  refine ⟨c, d, hc, ?_⟩
  filter_upwards [he, hv.preimage_mem_nhds (hU.mem_nhds hm),
    (F.continuous.continuousAt.comp hu).preimage_mem_nhds hn] with t ht hv' hu'
  have hh : F (u t) = v t := hinj hu' hv' ((congrFun hF _).trans ht)
  rw [← hh]
  exact (ha _).2

theorem log_height_germ {Z : Type*} [TopologicalSpace Z] {u v : Z → InouePlane × B} {z : Z}
    (hu : ContinuousAt u z) (hv : ContinuousAt v z) (he : p ∘ u =ᶠ[𝓝 z] q ∘ v) :
    ∃ r : ℝ, ∀ᶠ t in 𝓝 z, Real.log (height (v t).1) = r + Real.log (height (u t).1) := by
  obtain ⟨c, d, hc, ha⟩ := hp.affine_germ hq hu hv he
  refine ⟨Real.log c, ?_⟩
  filter_upwards [ha] with t ht
  have hh : height (v t).1 = c * height (u t).1 := by
    simp [height, ht]
  rw [hh, Real.log_mul hc.ne' (height_pos _).ne']

end ComplexGeometry.IsUpperFamilyCover

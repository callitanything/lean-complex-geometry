module

import ComplexGeometry.Surface.Inoue.Upper.Transition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import ComplexGeometry.Surface.Inoue.Upper.Family.FamilyCover
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The local differential and the height shifts of the upper half-plane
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

include hp

theorem transport {Y F K : Type*} [TopologicalSpace Y] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace K] [ChartedSpace K Y] {D : ModelWithCorners ℂ F K}
    (e : X ≃ₘ⟮C, D⟯ Y) {ρ : Y → B} (he : ρ ∘ e = π) :
    IsUpperFamilyCover D ρ (e ∘ p) where
  onto := e.surjective.comp hp.onto
  covering := hp.covering.homeomorph_comp e.toHomeomorph
  chart z := (hp.chart z).comp _ _ (e.isLocalDiffeomorph _)
  over z := (congrFun he _).trans (hp.over z)
  orbits b := by
    obtain ⟨H, hH, ho⟩ := hp.orbits b
    exact ⟨H, hH, fun x y ↦ e.injective.eq_iff.trans (ho x y)⟩

/-- There is a lift of a loop in every fiber along which the log height increases. -/
theorem exists_height_shift (b : B) (x : InouePlane) :
    ∃ y : InouePlane, p (x, b) = p (y, b) ∧ Real.log (height x) < Real.log (height y) ∧
      ∃ γ : Path (x, b) (y, b), ∀ t, π (p (γ t)) = b := by
  obtain ⟨H, hH, ho⟩ := hp.orbits b
  obtain ⟨g, hg, ha, _⟩ := hH.scale
  let a := PathConnectedSpace.somePath x (g • x)
  refine ⟨g • x, (ho _ _).mpr ⟨⟨g, hg⟩, rfl⟩, ?_, a.prod (Path.refl b), fun t ↦ hp.over _⟩
  rw [height_smul]
  exact Real.log_lt_log (height_pos x) (lt_mul_of_one_lt_left (height_pos x) ha)

omit hp in
theorem contDiffAt_log_height {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedSpace ℝ D] [IsScalarTower ℝ ℂ D] {u : D → InouePlane × B} {z : D}
    (hu : ContMDiffAt 𝓘(ℂ, D) J ∞ u z) :
    ContDiffAt ℝ ∞ (fun t ↦ Real.log (height (u t).1)) z := by
  have hd : ContMDiffAt 𝓘(ℂ, D) 𝓘(ℂ, ℂ) ∞ (fun t ↦ (u t).1.val.1) z :=
    contDiff_fst.contMDiff.contMDiffAt.comp z
      (contMDiff_subtypeVal.contMDiffAt.comp z hu.fst)
  have hw := (contMDiffAt_iff_contDiffAt.mp hd).restrict_scalars ℝ
  exact (Complex.imCLM.contDiff.contDiffAt.comp z hw).log (height_pos _).ne'

variable [IsManifold 𝓘(ℂ, ℂ) ∞ B] [SimplyConnectedSpace B] [LocallyPathConnectedSpace B]

include hq

/-- In a parameter domain the real differential is independent of local lifts. -/
theorem log_height_fderiv {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {u v : D → InouePlane × B} {z : D} (hu : ContinuousAt u z) (hv : ContinuousAt v z)
    (he : p ∘ u =ᶠ[𝓝 z] q ∘ v) :
    fderiv ℝ (fun t ↦ Real.log (height (v t).1)) z =
      fderiv ℝ (fun t ↦ Real.log (height (u t).1)) z := by
  obtain ⟨r, hr⟩ := hp.log_height_germ hq hu hv he
  have h : (fun t ↦ Real.log (height (v t).1)) =ᶠ[𝓝 z]
      (fun t ↦ r + Real.log (height (u t).1)) := hr
  rw [h.fderiv_eq, fderiv_const_add]

end ComplexGeometry.IsUpperFamilyCover

module

import ComplexGeometry.AnalyticSet.Period.LinePeriod
import ComplexGeometry.Topology.Period.Path.PathFamilyPeriod
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import ComplexGeometry.AnalyticSet.Period.DiscPeriodTest
import ComplexGeometry.Analysis.Hypersurface.Path.AnalyticTrace

/-!
# Vanishing of periods on a convex domain off an analytic zero set

Use the complex lines through a point of the complement. A path in
the parameter plane still avoids the zeros for all nearby endpoints.
-/

noncomputable section

open Set Filter Function TopologicalSpace Metric
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

variable {R : Type*} [AddCommGroup R]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Test only straight discs with center in the missing set. -/
@[expose] public def ZeroOnAffineDiscs {X : Type*} [TopologicalSpace X] {U : Opens E}
    (V : Opens E) (i : C(U,X)) (L : FirstHomology X →+ R) : Prop :=
  ∀ x ∈ V, x ∉ U → ∀ (v : E) (j : C(UpperDisc.disc,U)), ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j →
    (∀ t, (j t).val = t.val • v + x) → ∀ b, ∀ a : FundamentalGroup UpperDisc.disc b,
      L (hurewicz ((i.comp j) b) (FundamentalGroup.map (i.comp j) b a)).toAdd = 0

namespace LinePeriod

variable {U V : Opens E} (x y : U) (hsub : (U : Set E) ⊆ V)

private def line (t : ℂ) : E := t • (y.val - x.val) + x.val

private theorem continuous_line : Continuous (line x y) := by unfold line; fun_prop

private theorem line_zero : line x y 0 = x.val := by simp [line]
private theorem line_one : line x y 1 = y.val := by simp [line]

private def plane (V : Opens E) : Opens ℂ :=
  ⟨line x y ⁻¹' (V : Set E), V.isOpen.preimage (continuous_line x y)⟩

private def domain (V : Opens E) : Opens (plane x y V) :=
  ⟨{t | line x y t.val ∈ U}, U.isOpen.preimage
    ((continuous_line x y).comp continuous_subtypeVal)⟩

private theorem convex_plane (hc : Convex ℝ (V : Set E)) :
    Convex ℝ (plane x y V : Set ℂ) := by
  intro a ha b hb s t hs ht hst
  have he : line x y (s • a + t • b) = s • line x y a + t • line x y b := by
    simp only [line, add_smul, smul_add, smul_assoc]
    rw [add_add_add_comm, ← add_smul, hst, one_smul]
  change line x y _ ∈ V
  rw [he]
  exact hc ha hb hs ht hst

private def eval (V : Opens E) : C(domain x y V, U) :=
  ⟨fun t ↦ ⟨line x y t.val.val, t.property⟩, ((continuous_line x y).comp
    (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _⟩

private theorem holomorphic_eval (V : Opens E) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ∞ (eval x y V) := by
  apply (ContMDiff.subtypeVal_comp_iff U _).mp
  have hh : ContDiff ℂ ∞ (line x y) := by unfold line; fun_prop
  exact hh.contMDiff.comp (contMDiff_subtypeVal.comp contMDiff_subtypeVal)

private def start (hsub : (U : Set E) ⊆ V) : domain x y V :=
  ⟨⟨0, show line x y 0 ∈ V by rw [line_zero]; exact hsub x.property⟩,
    show line x y 0 ∈ U by rw [line_zero]; exact x.property⟩

private def finish (hsub : (U : Set E) ⊆ V) : domain x y V :=
  ⟨⟨1, show line x y 1 ∈ V by rw [line_one]; exact hsub y.property⟩,
    show line x y 1 ∈ U by rw [line_one]; exact y.property⟩

private theorem exists_path (hc : Convex ℝ (V : Set E)) {g : E → F}
    (hg : AnalyticOnNhd ℂ g (V : Set E)) (hu : ∀ t : E, t ∈ U ↔ t ∈ V ∧ g t ≠ 0) :
    ∃ γ : Path (0 : ℂ) 1, ∀ t, line x y (γ t) ∈ U := by
  have h₀ : line x y 0 ∈ U := by rw [line_zero]; exact x.property
  have h₁ : line x y 1 ∈ U := by rw [line_one]; exact y.property
  have ha : AnalyticOnNhd ℂ (g ∘ line x y) (plane x y V : Set ℂ) :=
    hg.comp (fun z _ ↦ by unfold line; fun_prop) (fun _ h ↦ h)
  have hp := isPathConnected_ne_zero_of_analytic_line (plane x y V).isOpen
    ((convex_plane x y hc).isConnected ⟨0, ((hu _).mp h₀).1⟩) ha
    ⟨0, (hu _).mp h₀⟩
  obtain ⟨γ, hγ⟩ := hp.joinedIn 0 ((hu _).mp h₀) 1 ((hu _).mp h₁)
  exact ⟨γ, fun t ↦ (hu _).mpr (hγ t)⟩

private theorem paths (hsub : (U : Set E) ⊆ V) (γ : Path (0 : ℂ) 1)
    (hγ : ∀ t, line x y (γ t) ∈ U) :
    ∃ W : Set U, IsOpen W ∧ y ∈ W ∧
      ∃ δ : ∀ z : W, Path (start x z.val hsub) (finish x z.val hsub),
        Continuous (fun w : unitInterval × W ↦ eval x w.2.val V (δ w.2 w.1)) := by
  let P := fun w : unitInterval × U ↦ line x w.2 (γ w.1)
  have hc : Continuous P := by unfold P line; fun_prop
  have hs : (univ : Set unitInterval) ×ˢ {y} ⊆ P ⁻¹' (U : Set E) := by
    rintro ⟨t, z⟩ ⟨_, hz⟩
    change z = y at hz
    subst z
    exact hγ t
  obtain ⟨A, W, _, ho, ha, hw, hp⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton (U.isOpen.preimage hc) hs
  have hm (z : W) (t) : line x z.val (γ t) ∈ U := hp (show (t, z.val) ∈ A ×ˢ W from
    ⟨ha (mem_univ _), z.property⟩)
  let δ (z : W) : Path (start x z.val hsub) (finish x z.val hsub) :=
    { toFun := fun t ↦ ⟨⟨γ t, hsub (hm z t)⟩, hm z t⟩
      continuous_toFun := (γ.continuous.subtype_mk _).subtype_mk _
      source' := Subtype.ext (Subtype.ext γ.source)
      target' := Subtype.ext (Subtype.ext γ.target) }
  exact ⟨W, ho, hw rfl, δ, (hc.comp (continuous_fst.prodMk
    (continuous_subtypeVal.comp continuous_snd))).subtype_mk _⟩

variable {X A I : Type*} [TopologicalSpace X] [NormedAddCommGroup A] [NormedSpace ℂ A]
  [TopologicalSpace I] [ChartedSpace I X] {C : ModelWithCorners ℂ A I}
  {L : FirstHomology X →+ R}

/-- No regularity of the zero set, finite-dimensionality of the analytic
target or transversality of the complex lines is assumed. -/
public theorem _root_.ComplexGeometry.ZeroOnAffineDiscs.zero_on_convex
    (hp : HasPeriodPotential L)
    (hc : Convex ℝ (V : Set E)) {g : E → F} (hg : AnalyticOnNhd ℂ g (V : Set E))
    (hu : ∀ t : E, t ∈ U ↔ t ∈ V ∧ g t ≠ 0)
    (i : C(U, X)) (hd : ZeroOnAffineDiscs V i L)
    (z : U) (γ : Path z z) :
    L (hurewicz (i z) (.of (.mk (γ.map i.continuous)))).toAdd = 0 := by
  have hsub : (U : Set E) ⊆ V := fun _ ht ↦ ((hu _).mp ht).1
  let f := fun y : U ↦ i.comp (eval z y V)
  refine hp.zero_of_path_families i (i z) (D := fun y ↦ domain z y V)
    (fun y ↦ start z y hsub) (fun y ↦ finish z y hsub) f
    (fun y ↦ congrArg i (Subtype.ext (line_zero z y)))
    (fun y ↦ congrArg i (Subtype.ext (line_one z y))) ?_ ?_ z γ
  · intro y δ
    have ha : AnalyticOnNhd ℂ (g ∘ line z y) (plane z y V : Set ℂ) :=
      hg.comp (fun _ _ ↦ by unfold line; fun_prop) (fun _ h ↦ h)
    refine ZeroOnRescaledDiscs.zero_on_line hp (convex_plane z y hc) ha
      (fun t ↦ (hu _).trans (and_iff_right t.property)) (f y) ?_ _ (.of (.mk δ))
    intro x hx r _ j hj he
    refine hd (line z y x.val) x.property hx ((r : ℂ) • (y.val - z.val))
      ((eval z y V).comp j) ((holomorphic_eval z y V).comp hj) ?_
    intro t
    change line z y (j t).val.val = _
    rw [he]
    simp only [line,add_smul,mul_smul,smul_comm (r : ℂ) t.val,add_assoc]
  · intro y
    obtain ⟨α, hα⟩ := exists_path z y hc hg hu
    obtain ⟨W, ho, hy, δ, hδ⟩ := paths z y hsub α hα
    exact ⟨W, ho, hy, δ, i.continuous.comp hδ⟩

public theorem _root_.ComplexGeometry.ZeroOnPuncturedDiscs.zero_on_convex
    (hd : ZeroOnPuncturedDiscs C L) (hp : HasPeriodPotential L)
    (hc : Convex ℝ (V : Set E)) {g : E → F} (hg : AnalyticOnNhd ℂ g (V : Set E))
    (hu : ∀ t : E, t ∈ U ↔ t ∈ V ∧ g t ≠ 0)
    (i : C(U, X)) (hi : ContMDiff 𝓘(ℂ, E) C ∞ i)
    (z : U) (γ : Path z z) :
    L (hurewicz (i z) (.of (.mk (γ.map i.continuous)))).toAdd = 0 :=
  ZeroOnAffineDiscs.zero_on_convex hp hc hg hu i
    (fun _ _ _ _ _ hj _ ↦ hd _ (hi.comp hj)) z γ

end LinePeriod

end ComplexGeometry

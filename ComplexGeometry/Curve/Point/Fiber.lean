module

public import ComplexGeometry.Fibration.DirectImage.Map
public import ComplexGeometry.LineBundle.Cohomology.Basic
public import ComplexGeometry.LineBundle.Section.Compact
public import ComplexGeometry.LineBundle.Frame.LocalFrame
public import ComplexGeometry.Sheaf.Coherent.FiniteCohomology
public import Oka.FiniteCohomology
import Oka.LocalImage

/-!
# The fiber of a line as a sheaf supported at one point

Use the direct image of the pulled-back line on the zero-dimensional
complex vector space. Evaluation is a sheaf epimorphism even when
there are no nonzero global sections.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

theorem contMDiff_pointInclusion (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E M] (b : M) :
    ContMDiff 𝓘(ℂ, Fin 0 → ℂ) 𝓘(ℂ, E) ∞ (fun _ : Fin 0 → ℂ ↦ b) := by
  exact contMDiff_const

variable (K : LineCocycle E M κ) (b : M)

/-- The skyscraper of the fiber at `b` in the category of holomorphic modules. -/
def pointModule : SheafOfModules.{0} (holomorphicStructureSheaf E M) :=
  (holomorphicPushforward (contMDiff_pointInclusion E b)).obj
    (K.pullback (contMDiff_pointInclusion E b)).moduleSheaf

/-- Evaluation on the fiber, with no choice of local trivialization. -/
def pointEvaluation : K.moduleSheaf ⟶ K.pointModule b :=
  directMap (contMDiff_pointInclusion E b)
    (Hom.identity (K.pullback (contMDiff_pointInclusion E b)))

theorem pointEvaluation_apply {U : Opens M} (s : K.sectionsOn U)
    (x : fiberTube (contMDiff_pointInclusion E b).continuous U) :
    (show (K.pullback (contMDiff_pointInclusion E b)).sectionsOn
      (fiberTube (contMDiff_pointInclusion E b).continuous U) from
        (K.pointEvaluation b).val.app (op U) s).val x = s.val ⟨b, x.property⟩ := by
  change (Hom.identity (K.pullback (contMDiff_pointInclusion E b))).val x.val *
    s.val (tubeProjection (contMDiff_pointInclusion E b).continuous U x) = _
  rw [Hom.identity_apply, one_mul]
  congr 1

theorem pointEvaluation_eq_zero_iff {U : Opens M} (s : K.sectionsOn U) :
    (K.pointEvaluation b).val.app (op U) s = 0 ↔ ∀ hb : b ∈ U, s.val ⟨b, hb⟩ = 0 := by
  constructor
  · intro h hb
    let x : fiberTube (contMDiff_pointInclusion E b).continuous U := ⟨0, hb⟩
    have he := congrArg (fun t : (K.pullback (contMDiff_pointInclusion E b)).sectionsOn
      (fiberTube (contMDiff_pointInclusion E b).continuous U) ↦ t.val x) h
    change (show (K.pullback (contMDiff_pointInclusion E b)).sectionsOn
      (fiberTube (contMDiff_pointInclusion E b).continuous U) from
        (K.pointEvaluation b).val.app (op U) s).val x = 0 at he
    rw [K.pointEvaluation_apply b s x] at he
    exact he
  · intro h
    apply Subtype.ext
    funext x
    change (show (K.pullback (contMDiff_pointInclusion E b)).sectionsOn
      (fiberTube (contMDiff_pointInclusion E b).continuous U) from
        (K.pointEvaluation b).val.app (op U) s).val x = 0
    rw [K.pointEvaluation_apply b s x]
    exact h x.property

theorem epi_pointEvaluation : Epi (K.pointEvaluation b) := by
  apply Oka.Transfer.epi_of_lifts
  intro U t x hx
  let V : Opens M := U ⊓ K.domain (K.indexAt x)
  have hVU : V ≤ U := inf_le_left
  have hxV : x ∈ V := ⟨hx, K.mem_domain x⟩
  have j : fiberTube (contMDiff_pointInclusion E b).continuous V ≤
      fiberTube (contMDiff_pointInclusion E b).continuous U := fun _ hz ↦ hVU hz
  change (K.pullback (contMDiff_pointInclusion E b)).sectionsOn
    (fiberTube (contMDiff_pointInclusion E b).continuous U) at t
  by_cases hb : b ∈ V
  · let y : fiberTube (contMDiff_pointInclusion E b).continuous U := ⟨0, hVU hb⟩
    let z : V := ⟨b, hb⟩
    let f := K.localFrame (inf_le_right : V ≤ K.domain (K.indexAt x))
    let alpha : ℂ := t.val y / f.val z
    let v : K.sectionsOn V := alpha • f
    refine ⟨V, hVU, hxV, v, ?_⟩
    change (K.pointEvaluation b).val.app (op V) v = _
    apply Subtype.ext
    funext q
    change (show (K.pullback (contMDiff_pointInclusion E b)).sectionsOn
      (fiberTube (contMDiff_pointInclusion E b).continuous V) from
        (K.pointEvaluation b).val.app (op V) v).val q =
      t.val (Opens.inclusion j q)
    change (Hom.identity (K.pullback (contMDiff_pointInclusion E b))).val q.val *
      v.val (tubeProjection (contMDiff_pointInclusion E b).continuous V q) = _
    rw [Hom.identity_apply, one_mul]
    change alpha * f.val ⟨b, q.property⟩ = _
    have hf : f.val z ≠ 0 := K.localFrame_ne_zero inf_le_right z
    have he : (⟨b, q.property⟩ : V) = z := Subtype.ext rfl
    rw [he]
    change alpha * f.val z = t.val _
    have hq : (Opens.inclusion j q) = y :=
      Subtype.ext (Subsingleton.elim _ _)
    rw [hq]
    exact div_mul_cancel₀ _ hf
  · refine ⟨V, hVU, hxV, 0, ?_⟩
    change (K.pointEvaluation b).val.app (op V) 0 = _
    apply Subtype.ext
    funext q
    exact (hb q.property).elim

theorem isFlasque_pointModule :
    TopCat.Sheaf.IsFlasque (additiveSheaf (K.pointModule b)) := by
  let H := K.pullback (contMDiff_pointInclusion E b)
  have hfl : TopCat.Sheaf.IsFlasque (additiveSheaf H.moduleSheaf) := by
    constructor
    intro U V i
    apply (AddCommGrpCat.epi_iff_surjective _).mpr
    intro t
    by_cases hv : Nonempty V.unop
    · obtain ⟨y⟩ := hv
      have hu : U.unop = V.unop := by
        apply Opens.ext
        ext z
        constructor
        · intro _
          have heq : z = y.val := Subsingleton.elim _ _
          simp [heq]
        · intro hz
          exact i.unop.le hz
      have he : U = V := unop_injective hu
      subst V
      have hi : i = 𝟙 U := Subsingleton.elim _ _
      subst i
      exact ⟨t, by simp⟩
    · let : IsEmpty V.unop := not_nonempty_iff.mp hv
      have hsub : Subsingleton (H.sectionsOn V.unop) := by
        constructor
        intro s t
        apply Subtype.ext
        funext x
        exact isEmptyElim x
      refine ⟨0, ?_⟩
      change (show H.sectionsOn V.unop from (additiveSheaf H.moduleSheaf).obj.map i 0) =
        (show H.sectionsOn V.unop from t)
      exact hsub.elim _ _
  exact Oka.Cartan.push_flasque
    (TopCat.ofHom ⟨fun _ : Fin 0 → ℂ ↦ b, (contMDiff_pointInclusion E b).continuous⟩) hfl

theorem subsingleton_cohomology_pointModule (q : ℕ) :
    Subsingleton (moduleCohomology (K.pointModule b) (q + 1)) := by
  exact Oka.Cartan.flasque_acyclic q (K.isFlasque_pointModule b)

theorem finrank_cohomology_pointModule_zero [T1Space M] :
    Module.finrank ℂ (moduleCohomology (K.pointModule b) 0) = 1 := by
  let H := K.pullback (contMDiff_pointInclusion E b)
  have htriv : H.IsTrivial := by
    refine ⟨⟨1, ?_⟩, ?_⟩
    · apply H.mem_sections_iff_at_index.mpr
      intro x
      have he : H.coeff (1 : (Fin 0 → ℂ) → ℂ) (H.indexAt x) = 1 := by
        funext y
        have hy : y = x := Subsingleton.elim _ _
        subst y
        simp only [H.coeff_indexAt, Pi.one_apply]
      rw [he]
      exact contMDiffAt_const
    · intro x
      exact one_ne_zero
  have hc : IsClosedMap (fun _ : Fin 0 → ℂ ↦ b) := isClosedMap_const
  have hf : ∀ y : M, ((fun _ : Fin 0 → ℂ ↦ b) ⁻¹' {y}).Finite := fun y ↦ Set.toFinite _
  have hrank := ((finiteDirectImageEquiv (contMDiff_pointInclusion E b) hc hf H.moduleSheaf 0).symm.trans
    H.cohomologyZero).finrank_eq
  change Module.finrank ℂ (moduleCohomology (K.pointModule b) 0) =
    Module.finrank ℂ H.sections at hrank
  exact hrank.trans htriv.finrank_eq_one

end ComplexGeometry.LineCocycle

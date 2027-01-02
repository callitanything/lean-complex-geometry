module

public import ComplexGeometry.LineBundle.Sheaf.Basic
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.Sheaf.HolomorphicForm.Basic
public import TauCeti.Analysis.Normed.Module.Alternating.TopDegree

/-!
# Holomorphic forms of top degree and the canonical line

The value on a fixed basis of the model space is the coefficient of the
canonical line in its preferred frames. A change of the basis multiplies
the comparison by a constant determinant.
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.HolomorphicForm

open HolomorphicDeRham (representative representative_apply)

open CategoryTheory Opposite Module

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {n : ℕ} (e : Basis (Fin n) ℂ E)

/-- Evaluation on the basis. The inverse uses the determinant form. TauCeti's
`Module.Basis.topFormEquiv` is not used, because its definition is not exposed
and values would not reduce by computation. -/
@[expose] def topEquiv : (E [⋀^Fin n]→L[ℂ] ℂ) ≃L[ℂ] ℂ :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (ContinuousAlternatingMap.apply ℂ E ℂ e)
    ((ContinuousLinearMap.id ℂ ℂ).smulRight e.continuousDet)
    (by
      ext
      change ((1 : ℂ) • e.continuousDet) e = (1 : ℂ)
      rw [one_smul,Basis.continuousDet_apply,e.det_self])
    (ContinuousLinearMap.ext fun α ↦ ContinuousAlternatingMap.ext fun v ↦ by
      change α e * e.continuousDet v = α v
      rw [Basis.continuousDet_apply,α.apply_eq_det_mul e v,mul_comm])

/-- The top-form equivalence evaluates the form on the given basis. -/
theorem topEquiv_apply (α : E [⋀^Fin n]→L[ℂ] ℂ) : topEquiv e α = α e := rfl

/-- A change of basis multiplies the evaluation by a constant determinant. -/
theorem topEquiv_change (e' : Basis (Fin n) ℂ E) (α : E [⋀^Fin n]→L[ℂ] ℂ) :
    topEquiv e' α = e.det e' * topEquiv e α :=
  α.apply_eq_det_mul e (fun i ↦ e' i)

end Model

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {U : Opens X} {x a : X} {n : ℕ} (e : Basis (Fin n) ℂ E)

omit [FiniteDimensional ℂ E] in
/-- The chart change of a top form is the transition of the canonical line. -/
theorem topEquiv_inFrame (α : X → E [⋀^Fin n]→L[ℂ] ℂ) :
    topEquiv e (inFrame α a x) = transition E x a x * topEquiv e (α x) :=
  (α x).compContinuousLinearMap_apply_basis e (tangentCoordChange 𝓘(ℂ,E) a x x)

omit [FiniteDimensional ℂ E] in
theorem regularAt_iff_topEquiv (α : X → E [⋀^Fin n]→L[ℂ] ℂ) :
    RegularAt α x ↔
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ transition E y x y * topEquiv e (α y)) x := by
  have h : (fun y ↦ transition E y x y * topEquiv e (α y)) = topEquiv e ∘ inFrame α x :=
    funext fun _ ↦ (topEquiv_inFrame e α).symm
  rw [h]
  exact (contMDiffAt_equiv_comp_iff (topEquiv e)).symm

theorem mem_sections_iff_top (s : U → E [⋀^Fin n]→L[ℂ] ℂ) :
    s ∈ sections E n U ↔ (fun y ↦ topEquiv e (s y)) ∈ (canonicalLine E X).sectionsOn U := by
  refine Iff.trans ?_ ((canonicalLine E X).restrict U).mem_sections_iff_at_index.symm
  have h (y : U) : RegularAt (representative s) y.val ↔
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (((canonicalLine E X).restrict U).coeff
        (fun y ↦ topEquiv e (s y)) (((canonicalLine E X).restrict U).indexAt y)) y := by
    refine (regularAt_iff_topEquiv e (representative s)).trans ?_
    refine (contMDiffAt_subtype_iff (x := y)).symm.trans ?_
    have he : (fun z : U ↦ transition E z.val y.val z.val * topEquiv e (representative s z.val)) =
        ((canonicalLine E X).restrict U).coeff (fun y ↦ topEquiv e (s y))
          (((canonicalLine E X).restrict U).indexAt y) := by
      funext z
      rw [representative_apply _ z.property]
      rfl
    exact iff_of_eq (congrArg (fun f ↦ ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f y) he)
  exact ⟨fun hs y ↦ (h y).mp (hs y.val y.property),fun hs x hx ↦ (h ⟨x,hx⟩).mpr (hs ⟨x,hx⟩)⟩

/-- Top forms and sections of the canonical line, by evaluation on the basis. -/
@[expose] def topSectionsEquiv (U : Opens X) :
    sections E n U ≃ₗ[HolomorphicFunction E U] (canonicalLine E X).sectionsOn U where
  toFun s := ⟨fun y ↦ topEquiv e (s.val y),(mem_sections_iff_top e s.val).mp s.property⟩
  invFun t := ⟨fun y ↦ (topEquiv e).symm (t.val y),by
    apply (mem_sections_iff_top e _).mpr
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using t.property⟩
  left_inv s := Subtype.ext (funext fun y ↦ (topEquiv e).symm_apply_apply (s.val y))
  right_inv t := Subtype.ext (funext fun y ↦ (topEquiv e).apply_symm_apply (t.val y))
  map_add' s t := Subtype.ext (funext fun y ↦ map_add (topEquiv e) (s.val y) (t.val y))
  map_smul' g s := Subtype.ext (funext fun y ↦ map_smul (topEquiv e) (g y) (s.val y))

variable (X) in
/-- The sheaf of top forms is the sheaf of canonical sections. The
isomorphism evaluates a form on the given basis. -/
@[expose] def topIso : moduleSheaf E X n ≅ (canonicalLine E X).moduleSheaf :=
  (SheafOfModules.forget _).preimageIso (PresheafOfModules.isoMk
    (fun V ↦ (topSectionsEquiv (E := E) e V.unop).toModuleIso)
    (by intro A B f; ext; rfl))

/-- On an open set the top-form sheaf map is the comparison of sections. -/
theorem topIso_hom_app (U : Opens X) (s : sections E n U) :
    (topIso X e).hom.val.app (op U) s = topSectionsEquiv e U s := by
  change (((SheafOfModules.forget _).map (topIso X e).hom).app (op U)) s = _
  simp only [topIso,Functor.preimageIso_hom,Functor.map_preimage]
  rfl

/-- On an open set the inverse sheaf map is the inverse comparison of sections. -/
theorem topIso_inv_app (U : Opens X) (t : (canonicalLine E X).sectionsOn U) :
    (topIso X e).inv.val.app (op U) t = (topSectionsEquiv e U).symm t := by
  change (((SheafOfModules.forget _).map (topIso X e).inv).app (op U)) t = _
  simp only [topIso,Functor.preimageIso_inv,Functor.map_preimage]
  rfl

end ComplexGeometry.HolomorphicForm

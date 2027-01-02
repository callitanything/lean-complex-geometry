module

public import ComplexGeometry.Manifold.Germ.AnalyticChart
public import ComplexGeometry.LineBundle.Sheaf.Basic
public import ComplexGeometry.Sheaf.Module.Local.ModuleStalk
import ComplexGeometry.LineBundle.Frame.LocalFrame
public import ComplexGeometry.LineBundle.Sheaf.HomSheaf
public import ComplexGeometry.Manifold.Germ.HolomorphicGerms
public import ComplexGeometry.Sheaf.Stalk.StalkExact

/-!
# Representing germs of sections in a fixed frame
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open holomorphicGerms CategoryTheory Opposite Oka.Transfer

namespace LineCocycle

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {x : M} {f g : M → ℂ}
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  {v w : moduleStalk L.moduleSheaf x}

/-- The function agrees near the point with the coefficient in its preferred frame. -/
def RepresentsCoeff (v : moduleStalk L.moduleSheaf x) (f : M → ℂ) : Prop :=
  ∃ (U : Opens M) (hx : x ∈ U) (s : L.sectionsOn U), moduleGerm L.moduleSheaf hx s = v ∧
    ∀ y : U, f y.val = L.factor (L.indexAt y.val) (L.indexAt x) y.val * s.val y

theorem exists_representsCoeff (v : moduleStalk L.moduleSheaf x) :
    ∃ f : M → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x ∧ RepresentsCoeff v f := by
  classical
  obtain ⟨U,i,hx,s,rfl⟩ := exists_moduleGerm v (L.mem_domain x)
  change L.sectionsOn U at s
  let g := L.localCoeffEquiv i s
  let f := fun y : M ↦ if hy : y ∈ U then g ⟨y,hy⟩ else 0
  have he : (f ∘ Subtype.val : U → ℂ) = g := by
    funext y
    exact dite_eq_left y.property
  refine ⟨f,?_,U,hx,s,rfl,fun y ↦ (congrFun he y).trans (L.localCoeffEquiv_apply i s y)⟩
  have hd : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (f ∘ (Subtype.val : U → M)) ⟨x,hx⟩ := by
    rw [he]
    exact g.contMDiff _
  exact contMDiffAt_subtype_iff.mp hd

theorem RepresentsCoeff.eventuallyEq (a : RepresentsCoeff v f) (b : RepresentsCoeff v g) :
    f =ᶠ[𝓝 x] g := by
  obtain ⟨U,hx,s,hs,hf⟩ := a
  obtain ⟨V,hy,t,ht,hg⟩ := b
  obtain ⟨W,hw,i,j,he⟩ := moduleGerm_eq (hs.trans ht.symm)
  change L.restrictSections i s = L.restrictSections j t at he
  filter_upwards [W.isOpen.mem_nhds hw] with y hy'
  refine (hf ⟨y,i hy'⟩).trans (Eq.trans ?_ (hg ⟨y,j hy'⟩).symm)
  exact congrArg (fun u : L.sectionsOn W ↦
    L.factor (L.indexAt y) (L.indexAt x) y * u.val ⟨y,hy'⟩) he

theorem RepresentsCoeff.eq (a : RepresentsCoeff v f) (b : RepresentsCoeff w g)
    (he : f =ᶠ[𝓝 x] g) : v = w := by
  obtain ⟨U,hx,s,rfl,hf⟩ := a
  obtain ⟨V,hy,t,rfl,hg⟩ := b
  obtain ⟨D,hD,ho,hd⟩ := mem_nhds_iff.mp he
  let W : Opens M := U ⊓ V ⊓ L.domain (L.indexAt x) ⊓ ⟨D,ho⟩
  have hw : x ∈ W := ⟨⟨⟨hx,hy⟩,L.mem_domain x⟩,hd⟩
  have i : W ≤ U := fun _ hz ↦ hz.1.1.1
  have j : W ≤ V := fun _ hz ↦ hz.1.1.2
  have he' : L.restrictSections i s = L.restrictSections j t := by
    apply Subtype.ext
    funext z
    apply mul_left_cancel₀ (L.factor_ne_zero (L.mem_domain z.val) z.property.1.2)
    exact (hf ⟨z.val,i z.property⟩).symm.trans ((hD z.property.2).trans (hg ⟨z.val,j z.property⟩))
  exact (moduleGerm_res (A := L.moduleSheaf) i hw s).symm.trans
    ((congrArg (moduleGerm L.moduleSheaf hw) he').trans (moduleGerm_res (A := L.moduleSheaf) j hw t))

theorem exists_stalk_with_coeff [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
    (L : LineCocycle E M ι) (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x) :
    ∃ v : moduleStalk L.moduleSheaf x, RepresentsCoeff v f := by
  obtain ⟨V,hV,ho,hx⟩ := mem_nhds_iff.mp (eventually_contMDiffAt_scalar hf)
  let U : Opens M := L.domain (L.indexAt x) ⊓ ⟨V,ho⟩
  have hi : U ≤ L.domain (L.indexAt x) := inf_le_left
  have hu : x ∈ U := ⟨L.mem_domain x,hx⟩
  let g : HolomorphicFunction E U :=
    ⟨f ∘ Subtype.val, fun y ↦ contMDiffAt_subtype_iff.mpr (hV y.property.2)⟩
  let s := (L.localCoeffEquiv hi).symm g
  refine ⟨_,U,hu,s,rfl,fun y ↦ ?_⟩
  rw [← L.localCoeffEquiv_apply hi s y]
  exact congrArg (fun q : HolomorphicFunction E U ↦ q y) ((L.localCoeffEquiv hi).apply_symm_apply g).symm

end LineCocycle

end ComplexGeometry

module

public import ComplexGeometry.Surface.Inoue.Action.BaseAction
public import ComplexGeometry.Surface.Inoue.Family.Quotient
public import Mathlib.Geometry.Manifold.Submersion
import ComplexGeometry.Manifold.Product.ProductSubmersion
import ComplexGeometry.Manifold.Quotient.QuotientModels

/-!
# The quotient over a complex curve realizes the pullback of the positive family
-/

@[expose] public noncomputable section

open Function Set Filter
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.InouePlus

variable (P : InouePlus) {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] {f : B → ℂ}
  (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ f)

scoped instance changeHolomorphic : ContMDiffConstSMul 𝓘(ℂ, (ℂ × ℂ) × ℂ) ∞
    (P.ChangeGroup hf) (InouePlane × B) := by
  rw [modelWithCornersSelf_prod]
  exact ⟨P.change_holomorphic hf⟩

def toBase (x : P.Pullback hf) : B := (P.pullbackTrivialization hf x).2

def toFamily (x : P.Pullback hf) : P.Total :=
  P.trivialization.symm ((P.pullbackTrivialization hf x).1, f (P.toBase hf x))

theorem toBase_cover (z : InouePlane × B) : P.toBase hf (P.coverMap hf z) = z.2 := by
  rw [toBase, P.pullbackTrivialization_cover]

theorem toFamily_cover (z : InouePlane × B) :
    P.toFamily hf (P.coverMap hf z) = P.proj (z.1, f z.2) := by
  apply P.trivialization.injective
  rw [toFamily, P.trivialization.apply_symm_apply, P.toBase_cover, P.pullbackTrivialization_cover,
    P.trivialization_proj]

theorem parameter_toFamily (x : P.Pullback hf) :
    P.parameter (P.toFamily hf x) = f (P.toBase hf x) := by
  rw [parameter, toFamily, P.trivialization.apply_symm_apply]

theorem toBase_proper : IsProperMap (P.toBase hf) :=
  isProperMap_snd_of_compactSpace.comp (P.pullbackTrivialization hf).isProperMap

theorem toBase_surjective : Surjective (P.toBase hf) :=
  fun b ↦ ⟨_, P.toBase_cover hf (InouePlane.base, b)⟩

theorem pullback_ext {x y : P.Pullback hf} (h : P.toFamily hf x = P.toFamily hf y)
    (k : P.toBase hf x = P.toBase hf y) : x = y := by
  apply (P.pullbackTrivialization hf).injective
  apply Prod.ext _ k
  have hi := congrArg P.trivialization h
  rw [toFamily, toFamily, P.trivialization.apply_symm_apply, P.trivialization.apply_symm_apply] at hi
  exact congrArg (@Prod.fst P.d.Surface ℂ) hi

theorem pullback_point (x : P.Total) (b : B) (h : P.parameter x = f b) :
    ∃! z : P.Pullback hf, P.toFamily hf z = x ∧ P.toBase hf z = b := by
  let z := (P.pullbackTrivialization hf).symm ((P.trivialization x).1, b)
  have hz : P.toBase hf z = b := by
    dsimp only [toBase, z]
    rw [Homeomorph.apply_symm_apply]
  have hx : P.toFamily hf z = x := by
    apply P.trivialization.injective
    rw [toFamily, P.trivialization.apply_symm_apply, hz, ← h]
    dsimp only [z, parameter]
    rw [Homeomorph.apply_symm_apply]
  exact ⟨z, ⟨hx, hz⟩, fun w hw ↦
    P.pullback_ext hf (hw.1.trans hx.symm) (hw.2.trans hz.symm)⟩

variable [T2Space B] [LocallyCompactSpace B]

theorem pullback_quotient : IsQuotientCoveringMap (P.coverMap hf) (P.ChangeGroup hf) :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

variable [IsManifold 𝓘(ℂ, ℂ) ∞ B]

theorem coverMap_local : IsLocalDiffeomorph (𝓘(ℂ, ℂ × ℂ).prod 𝓘(ℂ, ℂ))
    𝓘(ℂ, (ℂ × ℂ) × ℂ) ∞ (P.coverMap hf) := by
  rw [← modelWithCornersSelf_prod]
  exact isLocalDiffeomorph_orbitProjection (P.ChangeGroup hf)

theorem toBase_holomorphic :
    ContMDiff 𝓘(ℂ, (ℂ × ℂ) × ℂ) 𝓘(ℂ, ℂ) ∞ (P.toBase hf) := by
  apply contMDiff_of_surjective_chart (P.coverMap_local hf) (P.pullback_quotient hf).surjective
  rw [show P.toBase hf ∘ P.coverMap hf = Prod.snd from funext (P.toBase_cover hf)]
  exact contMDiff_snd

theorem toBase_submersion :
    Manifold.IsSubmersion 𝓘(ℂ, (ℂ × ℂ) × ℂ) 𝓘(ℂ, ℂ) ∞ (P.toBase hf) :=
  isSubmersion_of_product_cover_base (P.coverMap_local hf)
    (P.pullback_quotient hf).surjective (funext (P.toBase_cover hf))

theorem toFamily_holomorphic :
    ContMDiff 𝓘(ℂ, (ℂ × ℂ) × ℂ) 𝓘(ℂ, (ℂ × ℂ) × ℂ) ∞ (P.toFamily hf) := by
  apply contMDiff_of_surjective_chart (P.coverMap_local hf) (P.pullback_quotient hf).surjective
  have he : P.toFamily hf ∘ P.coverMap hf = P.proj ∘ (fun z : InouePlane × B ↦ (z.1, f z.2)) :=
    funext (P.toFamily_cover hf)
  rw [he]
  exact P.proj_local.contMDiff.comp (contMDiff_fst.prodMk (hf.comp contMDiff_snd))

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X]
  [ChartedSpace E X]

theorem pullback_holomorphic_iff {k : X → P.Pullback hf} :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, (ℂ × ℂ) × ℂ) ∞ k ↔
      ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, (ℂ × ℂ) × ℂ) ∞ (P.toFamily hf ∘ k) ∧
      ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ (P.toBase hf ∘ k) := by
  refine ⟨fun h ↦ ⟨(P.toFamily_holomorphic hf).comp h,
    (P.toBase_holomorphic hf).comp h⟩, ?_⟩
  rintro ⟨ha, hb⟩ x
  let a := P.toFamily hf ∘ k
  let b := P.toBase hf ∘ k
  obtain ⟨z, hz⟩ := P.quotient.surjective (a x)
  let d := (P.proj_local z).localInverse
  have hx : a x ∈ d.source := hz ▸ (P.proj_local z).localInverse_mem_source
  have hd : ContMDiffAt 𝓘(ℂ, (ℂ × ℂ) × ℂ) (𝓘(ℂ, ℂ × ℂ).prod 𝓘(ℂ, ℂ)) ∞ d (a x) := by
    rw [← hz]
    exact (P.proj_local z).contMDiffAt_localInverse
  have hc : ContMDiffAt 𝓘(ℂ, E) (𝓘(ℂ, ℂ × ℂ).prod 𝓘(ℂ, ℂ)) ∞
      (fun u ↦ ((d (a u)).1, b u)) x :=
    (hd.comp x (ha x)).fst.prodMk (hb x)
  apply ((P.coverMap_local hf).contMDiff.contMDiffAt.comp x hc).congr_of_eventuallyEq
  filter_upwards [ha.continuous.continuousAt.preimage_mem_nhds
    (d.open_source.mem_nhds hx)] with u hu
  have hu' : P.proj (d (a u)) = a u := (P.proj_local z).localInverse_right_inv hu
  have hv : (d (a u)).2 = f (b u) :=
    (P.parameter_proj _).symm.trans
      ((congrArg P.parameter hu').trans (P.parameter_toFamily hf (k u)))
  apply P.pullback_ext hf
  · simp only [comp_apply, P.toFamily_cover]
    rw [← hv]
    exact hu'.symm
  · exact (P.toBase_cover hf ((d (a u)).1, b u)).symm

/-- The pullback represents compatible pairs of holomorphic maps. -/
theorem pullback_universal {a : X → P.Total} {b : X → B}
    (ha : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, (ℂ × ℂ) × ℂ) ∞ a)
    (hb : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ b)
    (he : P.parameter ∘ a = f ∘ b) :
    ∃! k : X → P.Pullback hf, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, (ℂ × ℂ) × ℂ) ∞ k ∧
      P.toFamily hf ∘ k = a ∧ P.toBase hf ∘ k = b := by
  choose k hk using fun x ↦ (P.pullback_point hf (a x) (b x) (congrFun he x)).exists
  have h₁ : P.toFamily hf ∘ k = a := funext fun x ↦ (hk x).1
  have h₂ : P.toBase hf ∘ k = b := funext fun x ↦ (hk x).2
  refine ⟨k, ⟨(P.pullback_holomorphic_iff hf).mpr ?_, h₁, h₂⟩, ?_⟩
  · rw [h₁, h₂]
    exact ⟨ha, hb⟩
  rintro j ⟨_, hj, hl⟩
  exact funext fun x ↦ P.pullback_ext hf (congrFun (hj.trans h₁.symm) x)
    (congrFun (hl.trans h₂.symm) x)

end ComplexGeometry.InouePlus

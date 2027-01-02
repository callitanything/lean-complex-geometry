module

public import ComplexGeometry.Sheaf.Support.FiniteSupport
public import ComplexGeometry.Sheaf.InverseImage.Germ.GermProduct
import ComplexGeometry.Manifold.Germ.AnalyticChart
import ComplexGeometry.Sheaf.Stalk.StalkExact

/-!
# Locally representable families of stalk elements
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka.Transfer holomorphicGerms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {U V : Opens M} {x : M}
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
  {v w : ∀ y, moduleStalk A y}

/-- A family of germs comes from a section near the given point. -/
def IsStalkSectionAt (v : ∀ y, moduleStalk A y) (x : M) : Prop :=
  ∃ (U : Opens M) (_ : x ∈ U) (a : A.val.obj (op U)),
    ∀ y (hy : y ∈ U), moduleGerm A hy a = v y

open scoped Classical

variable (A) in
def sectionFamily (a : A.val.obj (op U)) (y : M) : moduleStalk A y :=
  if hy : y ∈ U then moduleGerm A hy a else 0

theorem sectionFamily_apply (a : A.val.obj (op U)) (hy : x ∈ U) :
    sectionFamily A a x = moduleGerm A hy a := dite_eq_left hy

theorem isStalkSectionAt_sectionFamily (a : A.val.obj (op U)) (hx : x ∈ U) :
    IsStalkSectionAt (sectionFamily A a) x :=
  ⟨U,hx,a,fun _ hy ↦ (sectionFamily_apply a hy).symm⟩

theorem isStalkSectionAt_cohomologyZeroGerm (u : moduleCohomology A 0) (x : M) :
    IsStalkSectionAt (fun y ↦ cohomologyZeroGerm A y u) x :=
  ⟨⊤,trivial,moduleCohomologyZero A u,fun _ _ ↦ rfl⟩

theorem ext_cohomologyZeroGerm {u t : moduleCohomology A 0}
    (h : ∀ x, cohomologyZeroGerm A x u = cohomologyZeroGerm A x t) : u = t :=
  (moduleCohomologyZero A).injective (eq_of_moduleGerm_eq fun x _ ↦ h x)

namespace IsStalkSectionAt

theorem eventually (h : IsStalkSectionAt v x) : ∀ᶠ y in 𝓝 x, IsStalkSectionAt v y := by
  obtain ⟨U,hx,a,ha⟩ := h
  filter_upwards [U.isOpen.mem_nhds hx] with y hy
  exact ⟨U,hy,a,ha⟩

theorem eventuallyEq (hv : IsStalkSectionAt v x) (hw : IsStalkSectionAt w x) (he : v x = w x) :
    ∀ᶠ y in 𝓝 x, v y = w y := by
  obtain ⟨U,hx,a,ha⟩ := hv
  obtain ⟨V,hy,b,hb⟩ := hw
  obtain ⟨W,hz,i,j,hij⟩ := moduleGerm_eq ((ha x hx).trans (he.trans (hb x hy).symm))
  filter_upwards [W.isOpen.mem_nhds hz] with y h
  rw [← ha y (i h),← hb y (j h),← moduleGerm_res i h,← moduleGerm_res j h,hij]

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

open scoped moduleStalk

theorem eventually_smul {f : M → ℂ} (hv : IsStalkSectionAt v x)
    (hw : IsStalkSectionAt w x) (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x)
    (he : v x = ofFun hf • w x) :
    ∀ᶠ y in 𝓝 x, ∃ hy : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f y, v y = ofFun hy • w y := by
  obtain ⟨U,hx,a,ha⟩ := hw
  obtain ⟨D,hD,ho,hd⟩ := mem_nhds_iff.mp (eventually_contMDiffAt_scalar hf)
  let W : Opens M := U ⊓ ⟨D,ho⟩
  have i : W ≤ U := inf_le_left
  have hw : x ∈ W := ⟨hx,hd⟩
  let g : HolomorphicFunction E W :=
    ⟨f ∘ Subtype.val,fun y ↦ contMDiffAt_subtype_iff.mpr (hD y.property.2)⟩
  let b := g • rst A i a
  have hb (y : M) (hy : y ∈ W) :
      sectionFamily A b y = ofFun (hD hy.2) • w y := by
    have hh : ofOpen E hy g = ofFun (hD hy.2) := by
      apply (ofFun_eq_iff (contMDiffAt_extend g hy) _).mpr
      filter_upwards [W.isOpen.mem_nhds hy] with t ht
      exact extend_apply g ht
    rw [sectionFamily_apply b hy,← hh,← ha y (i hy),← moduleGerm_res i hy,
      ofOpen_smul_moduleGerm]
  have hz := hv.eventuallyEq (isStalkSectionAt_sectionFamily b hw) (he.trans (hb x hw).symm)
  filter_upwards [hz,W.isOpen.mem_nhds hw] with y hy hy'
  exact ⟨_,hy.trans (hb y hy')⟩

theorem exists_smul (hv : IsStalkSectionAt v x) (hw : IsStalkSectionAt w x)
    (he : ∃ u : holomorphicGerms E x, v x = u • w x) :
    ∃ f : M → ℂ, ∀ᶠ y in 𝓝 x, ∃ hy : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f y, v y = ofFun hy • w y := by
  obtain ⟨u,hu⟩ := he
  obtain ⟨f,hf,rfl⟩ := exists_rep u
  exact ⟨f,hv.eventually_smul hw hf hu⟩

end IsStalkSectionAt

end ComplexGeometry

module

public import ComplexGeometryHRR.BundleChern
public import ComplexGeometryHRR.CocycleKClass
public import ComplexGeometryHRR.SectionContinuity
import ANNS.ChapterIII.BundleTransport
public import ComplexGeometry.LineBundle.Sheaf.Basic
public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas

@[expose] public section

/-!
# The first Chern class of a line cocycle and of its sheaf of sections

A holomorphic bundle whose sheaf of sections is that of a line cocycle is isomorphic to the
bundle of the cocycle as a topological bundle. The isomorphism sends the value of a section at
a point to the value of the corresponding section.
-/

noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle CategoryTheory TopologicalSpace Opposite
open ComplexGeometry ComplexGeometry.ANNSComparison
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterII ANNS.ChapterII.Ringed
open scoped ContDiff Manifold Bundle Topology

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) {ι : Type*} (L : LineCocycle E X ι)
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (TotalSpace (H 1) V)]
  (P : HolBundle.Presentation (coordinateAtlas E X e) V 1)
  (h : changeBase E X e L.moduleSheaf ≅ P.sheaf)

/-- The value at a point of the section that corresponds to a section of the line. -/
def sectionValue {U : Opens X} (s : L.sectionsOn U) (x : U) : V x.val :=
  P.predicate.ev (h.hom.val.app (op U) s) x

theorem sectionValue_restrict {U W : Opens X} (hW : W ≤ U) (s : L.sectionsOn U) (x : W) :
    sectionValue E X e L P h (L.restrictSections hW s) x =
      sectionValue E X e L P h s ⟨x.val, hW x.property⟩ :=
  congrArg (fun a ↦ P.predicate.ev a x)
    (PresheafOfModules.naturality_apply h.hom.val (homOfLE hW).op s)

theorem sectionValue_smul {U : Opens X} (g : HolomorphicFunction E U) (s : L.sectionsOn U)
    (x : U) : sectionValue E X e L P h (letI := (L.restrict U).sectionsModule; g • s) x =
      g x • sectionValue E X e L P h s x := by
  let k : (coordinateAtlas E X e).scalarSheaf.obj.obj (op U) := (functionsEquiv E X e U).symm g
  let s' : (changeBase E X e L.moduleSheaf).val.obj (op U) := s
  have h₁ : (letI := (L.restrict U).sectionsModule; g • s : L.sectionsOn U) = k • s' := by
    change _ = functionsEquiv E X e U ((functionsEquiv E X e U).symm g) • s
    rw [RingEquiv.apply_symm_apply]
  have h₂ : h.hom.val.app (op U) (k • s') = k • h.hom.val.app (op U) s' :=
    (h.hom.val.app (op U)).hom.map_smul k s'
  have hk : ((functionsEquiv E X e U).symm g).val x = g x :=
    congrArg (fun f : HolomorphicFunction E U ↦ f x) ((functionsEquiv E X e U).apply_symm_apply g)
  refine (congrArg (fun a ↦ P.predicate.ev (h.hom.val.app (op U) a) x) h₁).trans ?_
  refine (congrArg (fun a ↦ P.predicate.ev a x) h₂).trans ?_
  exact (P.predicate.ev_smul ((functionsEquiv E X e U).symm g) _ x).trans (congrArg (· • _) hk)

/-- The vector in `V x` that corresponds to the preferred frame of the line at `x`. -/
def frameValue (x : X) : V x :=
  sectionValue E X e L P h (L.localFrame (le_refl (L.domain (L.indexAt x)))) ⟨x, L.mem_domain x⟩

/-- The value of a section is its coefficient in the preferred frame times the value of that
frame. -/
theorem sectionValue_eq {U : Opens X} (s : L.sectionsOn U) (x : U) :
    sectionValue E X e L P h s x = s.val x • frameValue E X e L P h x.val := by
  let i := L.indexAt x.val
  let W := U ⊓ L.domain i
  let y : W := ⟨x.val, x.property, L.mem_domain x.val⟩
  let g := L.localCoeffEquiv (inf_le_right : W ≤ L.domain i) (L.restrictSections inf_le_left s)
  have hg : L.restrictSections inf_le_left s =
      (letI := (L.restrict W).sectionsModule; g • L.localFrame (inf_le_right : W ≤ L.domain i)) :=
    ((L.localCoeffEquiv (inf_le_right : W ≤ L.domain i)).symm_apply_apply
      (L.restrictSections inf_le_left s)).symm
  have h₁ := sectionValue_restrict E X e L P h (inf_le_left : W ≤ U) s y
  have h₂ := sectionValue_restrict E X e L P h (inf_le_right : W ≤ L.domain i)
    (L.localFrame le_rfl) y
  have hy : g y = s.val x := by
    refine (L.localCoeffEquiv_apply _ _ y).trans ?_
    rw [L.self i x.val (L.mem_domain x.val), one_mul]
    rfl
  refine h₁.symm.trans ?_
  rw [hg, sectionValue_smul, hy]
  exact congrArg (s.val x • ·) h₂

theorem frameValue_ne_zero (x : X) : frameValue E X e L P h x ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := P.cover x
  let c : H 1 := fun _ ↦ 1
  have hs := isSection_write P k c
  let t := P.ofSection hs
  let s : L.sectionsOn (P.U k) := h.inv.val.app (op (P.U k)) t
  have ht : h.hom.val.app (op (P.U k)) (h.inv.val.app (op (P.U k)) t) = t :=
    congrArg (fun q : P.sheaf ⟶ P.sheaf ↦ (q.val.app (op (P.U k))).hom t) h.inv_hom_id
  have hv : sectionValue E X e L P h s ⟨x, hk⟩ = P.write k x c :=
    (congrArg (fun a ↦ P.predicate.ev a ⟨x, hk⟩) ht).trans (P.ev_ofSection hs ⟨x, hk⟩)
  rw [sectionValue_eq, h0, smul_zero] at hv
  have hr := P.read_write hk c
  rw [← hv, map_zero] at hr
  exact zero_ne_one (congrFun hr 0)

/-- The linear map on fibers that sends values of sections to values of sections. -/
def lineFiberMap (x : X) : L.bundleCore.Fiber x →ₗ[ℂ] V x :=
  LinearMap.toSpanSingleton ℂ (V x) (frameValue E X e L P h x)

theorem lineFiberMap_bijective (x : X) : Function.Bijective (lineFiberMap E X e L P h x) := by
  have : FiniteDimensional ℂ (V x) := P.finiteDimensional x
  have : FiniteDimensional ℂ (L.bundleCore.Fiber x) := inferInstanceAs (FiniteDimensional ℂ ℂ)
  have hi : Function.Injective (lineFiberMap E X e L P h x) :=
    smul_left_injective ℂ (frameValue_ne_zero E X e L P h x)
  refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi⟩
  exact (Module.finrank_self ℂ).trans (P.rank x).symm

attribute [local instance] normOnFiber scalarsOnFiber
-- The names keep these instances apart from the unnamed ones in `CocycleFrameIso`.
local instance lineTotalTopology : TopologicalSpace (TotalSpace Unit L.bundleCore.Fiber) :=
  unitTopology L.bundleCore.Fiber
local instance lineFiniteRank : IsFiniteRank L.bundleCore.Fiber := line_finite L.bundleCore.Fiber

/-- Near a point the fiber map is the coefficient in a frame times the value of that frame. -/
theorem lineFiberMap_eq (i : ι) (x : L.domain i) (v : L.bundleCore.Fiber x.val) :
    lineFiberMap E X e L P h x.val v = (L.bundleCore.localTriv i ⟨x.val, v⟩).2 •
      sectionValue E X e L P h (L.localFrame (le_refl (L.domain i))) x := by
  rw [sectionValue_eq, smul_smul]
  refine congrArg (fun a : ℂ ↦ a • frameValue E X e L P h x.val) ?_
  have hx := L.mem_domain x.val
  change (show ℂ from v) = L.factor (L.indexAt x.val) i x.val * (show ℂ from v) *
    L.factor i (L.indexAt x.val) x.val
  have hc := L.factor_inv x.property hx
  have hn := L.factor_ne_zero x.property hx
  rw [← hc]
  field_simp

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X] in
/-- The coefficient in a fixed frame is continuous on the total space over its domain. -/
theorem continuousAt_localTriv_snd (i : ι) (z₀ : TotalSpace Unit L.bundleCore.Fiber)
    (hz : z₀.proj ∈ L.domain i) :
    ContinuousAt (fun z : TotalSpace Unit L.bundleCore.Fiber ↦
      (L.bundleCore.localTriv i (⟨z.proj, z.snd⟩ : TotalSpace ℂ L.bundleCore.Fiber)).2) z₀ := by
  have ho : ContinuousAt (L.bundleCore.localTriv i) (toModel L.bundleCore.Fiber z₀) :=
    (L.bundleCore.localTriv i).continuousAt ((L.bundleCore.localTriv i).mem_source.mpr hz)
  exact ContinuousAt.comp (f := fun z : TotalSpace Unit L.bundleCore.Fiber ↦
    L.bundleCore.localTriv i (toModel L.bundleCore.Fiber z)) continuous_snd.continuousAt
      (ContinuousAt.comp (f := toModel L.bundleCore.Fiber) ho
        (toModel L.bundleCore.Fiber).continuous.continuousAt)

/-- The fiber map is continuous on the total spaces. -/
theorem continuous_lineFiberMap : letI := modelTopology (H 1) V
    Continuous (fun z : TotalSpace Unit L.bundleCore.Fiber ↦
      (⟨z.proj, lineFiberMap E X e L P h z.proj z.snd⟩ : TotalSpace Unit V)) := by
  let := modelTopology (H 1) V
  refine continuous_iff_continuousAt.mpr fun z₀ ↦ ?_
  refine (Topology.IsInducing.continuousAt_iff
    (⟨rfl⟩ : Topology.IsInducing (unitTotalEquiv (H 1) V))).mpr ?_
  let i := L.indexAt z₀.proj
  let m (_ : Unit) (y : L.domain i) : V y.val := sectionValue E X e L P h (L.localFrame le_rfl) y
  exact continuousAt_sum_sections P (m := m) (fun _ ↦ P.ev_section _)
    (p := fun z : TotalSpace Unit L.bundleCore.Fiber ↦ z.proj)
    (c := fun _ z ↦
      (L.bundleCore.localTriv i (⟨z.proj, z.snd⟩ : TotalSpace ℂ L.bundleCore.Fiber)).2)
    (L.mem_domain z₀.proj) (continuous_proj (E := L.bundleCore.Fiber)).continuousAt
    (fun _ ↦ continuousAt_localTriv_snd E X L i z₀ (L.mem_domain z₀.proj))
    fun z hz ↦ by
      rw [Fintype.sum_unique]
      exact lineFiberMap_eq E X e L P h i ⟨z.proj, hz⟩ z.snd

/-- The continuous bundle map given by `lineFiberMap`. -/
def lineBundleHom : letI := modelTopology (H 1) V
    AtiyahSinger.ComplexBundle.Hom L.bundleCore.Fiber V :=
  letI := modelTopology (H 1) V
  ⟨lineFiberMap E X e L P h, continuous_lineFiberMap E X e L P h⟩

/-- The bundle of the cocycle and the holomorphic bundle are isomorphic as topological complex
vector bundles. -/
def lineBundleIso : letI := modelTopology (H 1) V
    AtiyahSinger.ComplexBundle.Iso L.bundleCore.Fiber V := by
  letI := modelTopology (H 1) V
  letI := coefficient_finite P
  exact (lineBundleHom E X e L P h).toIso (lineFiberMap_bijective E X e L P h)

variable [T2Space X] [CompactSpace X]

include h in
/-- The rational first Chern class of the holomorphic bundle is the image of `indexChern L`. See
`index_chern_lift` for the comparison with `LineCocycle.firstChern`. -/
theorem bundleChern_one_eq_indexChern :
    bundleChern P 1 = singularEvenCohomologyOf ℚ X 1
      (singularCohomologyRationalization X 2 (indexChern L)) := by
  let := modelTopology (H 1) V
  let := coefficient_finite P
  have hc := kZeroClass_eq_of_iso (lineBundleIso E X e L P h)
  rw [← (classCharacter_bundle P).2.1]
  exact congrArg (singularEvenCohomologyOf ℚ X 1)
    ((congrArg (chernCharacterKZeroComponent X 1) hc.symm).trans (cocycleKClass_first L))

end IndexInterop

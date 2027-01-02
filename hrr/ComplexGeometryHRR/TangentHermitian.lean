module

public import ComplexGeometryHRR.HermitianCoreMetric
public import ComplexGeometryHRR.TangentTotal
public import ComplexGeometryHRR.CotangentFlat
public import AtiyahSinger.Topology.ScalarSupportHomotopy
public import ANNS.ChapterIII.GlobalFundamental
public import AtiyahSinger.Topology.ContinuousHermitianMetric
public import AtiyahSinger.Topology.ModelBundleTopology

@[expose] public section

/-! Pair tangent vectors in the index library using the same metric
as in the real musical map. -/

noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ComplexGeometry ComplexGeometry.DolbeaultRealAtlas
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.OneOne ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric
open scoped ContDiff Manifold Bundle ComplexOrder InnerProductSpace

attribute [local instance] holTangentNorm holTangentNormedSpace sumTopology

variable {X : Type} [TopologicalSpace X] {n : ℕ} {A : Atlas X} (b : A.Pure n)
  (g : Fundamental.Metric b)

local notation "W" => EuclideanSpace ℝ (Fin (n * 2))
local notation "TM" => TangentBundle 𝓘(ℝ, W) X
local notation "RT" => (TangentSpace 𝓘(ℝ, W) : X → Type)
local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)

theorem continuous_interleaved_pair {Y : Type} [TopologicalSpace Y]
    (p : Y → X) (v w : Y → H n) :
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    Continuous (fun y ↦ (⟨p y, v y⟩ : TotalSpace Unit HT)) →
    Continuous (fun y ↦ (⟨p y, w y⟩ : TotalSpace Unit HT)) →
    Continuous (fun y ↦ OneOne.g (g.val (p y)) (v y) (w y)) := by
  let := b.charted
  let := b.complex 1
  let := modelTopology (H n) HT
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  intro hv hw
  let G := interleavedMetric b g
  let : RiemannianBundle RT := ⟨G.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle W RT :=
    ⟨⟨G.inner, G.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  let V := fun y ↦ (realToHolomorphic b (p y)).symm (v y)
  let U := fun y ↦ (realToHolomorphic b (p y)).symm (w y)
  have hv' : Continuous (fun y ↦ (⟨p y, V y⟩ : TM)) :=
    (realHolomorphicTotal b).symm.continuous.comp hv
  have hw' : Continuous (fun y ↦ (⟨p y, U y⟩ : TM)) :=
    (realHolomorphicTotal b).symm.continuous.comp hw
  have hc : Continuous (fun y ↦ ⟪V y, U y⟫_ℝ) :=
    Continuous.inner_bundle (F := W) (E := RT) (b := p) (v := V) (w := U) hv' hw'
  apply hc.congr
  intro y
  change OneOne.g (g.val (p y)) (realToHolomorphic b (p y) (V y))
    (realToHolomorphic b (p y) (U y)) = _
  rw [show realToHolomorphic b (p y) (V y) = v y from LinearEquiv.apply_symm_apply _ _,
    show realToHolomorphic b (p y) (U y) = w y from LinearEquiv.apply_symm_apply _ _]

/-- Joint continuity uses the total space topology, including mixed
pairs in different local frames. -/
def tangentHermitian :
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    ContinuousHermitianMetric HT := by
  letI := b.charted
  letI := b.complex 1
  letI := modelTopology (H n) HT
  letI := isFiniteRank_model (H n) HT
  refine {
    toCore := fun x ↦ tangentMatrixCore (g.val x) (g.property.1 x)
    isFiniteRank := inferInstance
    continuous_pairing := ?_ }
  let Z := TotalSpace Unit (HT ×ᵇ HT)
  let p := fun z : Z ↦ z.proj
  let v := fun z : Z ↦ (z.snd.2 : H n)
  let w := fun z : Z ↦ (z.snd.1 : H n)
  have hv := continuous_sum_snd (E := HT) (F := HT)
  have hw := continuous_sum_fst (E := HT) (F := HT)
  have hi := (Iso.scalar HT (ContinuousMap.const _ Complex.I)
    (fun _ ↦ Complex.I_ne_zero)).continuous_total.comp hw
  have hc := continuous_interleaved_pair b g p v w hv hw
  have hd := continuous_interleaved_pair b g p v (fun z ↦ Complex.I • w z) hv hi
  apply ((hc.ofReal.add ((continuous_const (y := Complex.I)).mul hd.ofReal)).div_const (2 : ℂ)).congr
  intro z
  exact antiholomorphicPart_real_matrix (g.val (p z)) (v z) (w z)

end IndexInterop

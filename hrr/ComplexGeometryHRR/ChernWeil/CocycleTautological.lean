module

public import ComplexGeometryHRR.LinePresentation
public import ComplexGeometryHRR.ChernWeil.ProjectiveDegreeTwo
import AtiyahSinger.Geometry.SmoothBundlePullback

/-!
# Line cocycles spanned by vectors

Vector functions on the domains of a line cocycle that change by its factors identify its line
with a family of lines in a fixed space. The first Chern class is then pulled back from projective
space.
-/

@[expose] public section
noncomputable section
namespace IndexInterop.ChernWeil
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle ComplexGeometry
open scoped Bundle Topology

attribute [local instance] normOnFiber scalarsOnFiber lineTotalTopology lineFiniteRank
attribute [local instance] HermitianProjectiveSpace.tautologicalLineTopology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

variable (V) in
/-- The projective space of a Hermitian space, as the space of projections onto lines. -/
abbrev LineSpace : Type := HermitianProjectiveSpace V InnerProductSpace.toCore

variable {E X : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X]
  [ChartedSpace E X] (K : LineCocycle E X ι)

local instance : IsFiniteRank (X := LineSpace V) (HermitianProjectiveSpace.TautologicalLine V) :=
  HermitianProjectiveSpace.isFiniteRank_tautologicalLine V

/-- The pulled back tautological line. -/
abbrev pulledLine (q : C(X, LineSpace V)) : X → Type :=
  (q : X → LineSpace V) *ᵖ (HermitianProjectiveSpace.TautologicalLine V)

local instance (q : C(X, LineSpace V)) : IsFiniteRank (pulledLine q) := isFiniteRank_pullback q

variable (q : C(X, LineSpace V)) (v : ι → X → V) (hc : ∀ i, ContinuousOn (v i) (K.domain i))
  (hn : ∀ i, ∀ x ∈ K.domain i, v i x ≠ 0)
  (hq : ∀ i, ∀ x ∈ K.domain i, v i x ∈ LinearMap.range (q x).val.toLinearMap)
  (hf : ∀ i j, ∀ x ∈ K.domain i, x ∈ K.domain j → v i x = K.factor i j x • v j x)

/-- The map of fibers that sends a frame to its vector. -/
def tautologicalFiberMap (x : X) : K.bundleCore.Fiber x →ₗ[ℂ] pulledLine q x :=
  LinearMap.toSpanSingleton ℂ (LinearMap.range (q x).val.toLinearMap)
    ⟨v (K.indexAt x) x, hq _ x (K.mem_domain x)⟩

include hf in
omit [FiniteDimensional ℂ V] in
theorem tautologicalFiberMap_eq (i : ι) (x : X) (hx : x ∈ K.domain i) (z : K.bundleCore.Fiber x) :
    (tautologicalFiberMap K q v hq x z).val =
      (K.bundleCore.localTriv i ⟨x, z⟩).2 • v i x := by
  change (show ℂ from z) • v (K.indexAt x) x =
    (K.factor (K.indexAt x) i x * (show ℂ from z)) • v i x
  rw [hf _ i x (K.mem_domain x) hx, smul_smul, mul_comm]

include hc hf in
omit [FiniteDimensional ℂ V] in
theorem continuous_tautologicalFiberMap :
    Continuous (fun z : TotalSpace Unit K.bundleCore.Fiber ↦
      (⟨z.proj, tautologicalFiberMap K q v hq z.proj z.snd⟩ :
        TotalSpace Unit (pulledLine q))) := by
  refine (inducing_pullbackTotalSpaceEmbedding Unit
    (HermitianProjectiveSpace.TautologicalLine V) q).continuous_iff.mpr ?_
  have hp : Continuous (fun z : TotalSpace Unit K.bundleCore.Fiber ↦ z.proj) :=
    continuous_proj (E := K.bundleCore.Fiber)
  refine hp.prodMk (continuous_induced_rng.mpr ((q.continuous.comp hp).prodMk ?_))
  refine continuous_iff_continuousAt.mpr fun z₀ ↦ ?_
  let i := K.indexAt z₀.proj
  have hd : (K.domain i : Set X) ∈ 𝓝 z₀.proj := (K.domain i).isOpen.mem_nhds (K.mem_domain _)
  have h₁ := continuousAt_localTriv_snd E X K i z₀ (K.mem_domain z₀.proj)
  have h₂ : ContinuousAt (fun z : TotalSpace Unit K.bundleCore.Fiber ↦ v i z.proj) z₀ :=
    ((hc i).continuousAt hd).comp hp.continuousAt
  refine (h₁.smul h₂).congr ?_
  filter_upwards [hp.continuousAt.preimage_mem_nhds hd] with z hz
  exact (tautologicalFiberMap_eq K q v hq hf i z.proj hz z.snd).symm

include hc hn hq hf in
/-- The first Chern class of the cocycle is pulled back from projective space. -/
theorem indexChern_eq_pullback : indexChern K =
    singularCohomologyPullback ℤ q 2 (HermitianProjectiveSpace.tautologicalChernRoot V) := by
  let F : Hom K.bundleCore.Fiber (pulledLine q) :=
    ⟨tautologicalFiberMap K q v hq, continuous_tautologicalFiberMap K q v hc hq hf⟩
  have hr (x : X) : Module.finrank ℂ (pulledLine q x) = 1 := (q x).property.2.1
  have hb (x : X) : Function.Bijective (F.linearMap x) := by
    have : FiniteDimensional ℂ (K.bundleCore.Fiber x) := inferInstanceAs (FiniteDimensional ℂ ℂ)
    have : FiniteDimensional ℂ (pulledLine q x) :=
      inferInstanceAs (FiniteDimensional ℂ (LinearMap.range (q x).val.toLinearMap))
    have hi : Function.Injective (F.linearMap x) := smul_left_injective ℂ fun h ↦
      hn _ x (K.mem_domain x) (congrArg Subtype.val h)
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((Module.finrank_self ℂ).trans (hr x).symm)).mp hi⟩
  let e := F.toIso hb
  let : ∀ x, NormedAddCommGroup (pulledLine q x) := fun x ↦
    inferInstanceAs (NormedAddCommGroup (LinearMap.range (q x).val.toLinearMap))
  let : ∀ x, NormedSpace ℂ (pulledLine q x) := fun x ↦
    inferInstanceAs (NormedSpace ℂ (LinearMap.range (q x).val.toLinearMap))
  let : IsFiniteRank (pulledLine q) := isFiniteRank_pullback q
  exact (firstChernClass_eq_of_iso _ (line_rank K.bundleCore.Fiber) hr e).trans
    (firstChernClass_pullback _ (fun P : LineSpace V ↦ P.property.2.1) q)

end IndexInterop.ChernWeil

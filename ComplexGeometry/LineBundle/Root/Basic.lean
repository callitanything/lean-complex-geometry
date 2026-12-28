module

public import ComplexGeometry.LineBundle.Bundle
public import ComplexGeometry.LineBundle.Section.Operations
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Roots of a trivialized positive power of a line bundle

The equation is expressed in the preferred frame at the base point. The
topology comes from the total space of the line, independently of any
regularity of the function selecting that frame.
-/

@[expose] public noncomputable section

open Bundle Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}

/-- The space of roots of a nowhere vanishing section of `L^n`. -/
@[ext]
structure Root (L : LineCocycle E M ι) (s : (L.power n).sections)
    (hn : 0 < n) (hs : ∀ x, s.val x ≠ 0) where
  base : M
  value : ℂ
  equation : value ^ n = s.val base

namespace Root

variable {L : LineCocycle E M ι} {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}

theorem value_ne_zero (r : L.Root s hn hs) : r.value ≠ 0 := by
  intro h
  exact hs r.base (r.equation.symm.trans (by rw [h, zero_pow hn.ne']))

/-- The coordinate in the fixed frame indexed by `i`. -/
def coord (i : ι) (r : L.Root s hn hs) : ℂ :=
  L.factor (L.indexAt r.base) i r.base * r.value

@[simp]
theorem coord_indexAt (r : L.Root s hn hs) :
    coord (L.indexAt r.base) r = r.value := by
  simp [coord, L.self _ _ (L.mem_domain r.base)]

theorem coord_pow (i : ι) (r : L.Root s hn hs) :
    coord i r ^ n = (L.power n).coeff s.val i r.base := by
  rw [coord, mul_pow, r.equation]
  rfl

theorem coord_ne_zero {i : ι} (r : L.Root s hn hs) (h : r.base ∈ L.domain i) :
    coord i r ≠ 0 := by
  exact mul_ne_zero (L.factor_ne_zero (L.mem_domain r.base) h) r.value_ne_zero

theorem existsUnique_coord {i : ι} {y : M} (hy : y ∈ L.domain i) (z : ℂ)
    (hz : z ^ n = (L.power n).coeff s.val i y) :
    ∃! r : L.Root s hn hs, r.base = y ∧ coord i r = z := by
  let a := L.factor (L.indexAt y) i y
  have ha : a ≠ 0 := L.factor_ne_zero (L.mem_domain y) hy
  have hv : (z / a) ^ n = s.val y := by
    rw [div_pow, hz]
    change (a ^ n * s.val y) / a ^ n = s.val y
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ ha)
  refine ⟨⟨y, z / a, hv⟩, ⟨rfl, ?_⟩, ?_⟩
  · change a * (z / a) = z
    exact mul_div_cancel₀ _ ha
  · intro r hr
    apply Root.ext hr.1
    have he := hr.2
    change L.factor (L.indexAt r.base) i r.base * r.value = z at he
    rw [hr.1] at he
    change a * r.value = z at he
    exact (eq_div_iff ha).2 (by simpa [mul_comm] using he)

theorem surjective_base : Surjective (base (s := s) (hn := hn) (hs := hs)) := by
  intro y
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (s.val y) hn
  exact ⟨⟨y, v, hv⟩, rfl⟩

/-- Inclusion of the root equation into the glued total space. -/
def point (r : L.Root s hn hs) : L.bundleCore.TotalSpace := ⟨r.base, r.value⟩

instance instTopologicalSpace : TopologicalSpace (L.Root s hn hs) :=
  TopologicalSpace.induced point inferInstance

theorem isEmbedding_point :
    Topology.IsEmbedding (point (s := s) (hn := hn) (hs := hs)) := by
  exact ⟨⟨rfl⟩, fun _ _ h ↦ Root.ext (congrArg (fun p ↦ p.proj) h)
    (congrArg (fun p : L.bundleCore.TotalSpace ↦ (p.snd : ℂ)) h)⟩

theorem continuous_base : Continuous (base (s := s) (hn := hn) (hs := hs)) := by
  exact (FiberBundle.continuous_proj ℂ L.bundleCore.Fiber).comp isEmbedding_point.continuous

theorem continuousAt_iff {X : Type*} [TopologicalSpace X] {f : X → L.Root s hn hs}
    {x : X} {i : ι} (hi : (f x).base ∈ L.domain i) :
    ContinuousAt f x ↔ ContinuousAt (base ∘ f) x ∧ ContinuousAt (coord i ∘ f) x := by
  let e := (L.bundleCore.localTriv i).toOpenPartialHomeomorph
  have he : e ∘ point ∘ f = fun y ↦ ((f y).base, coord i (f y)) := by
    funext y
    rfl
  have aux (hb : ContinuousAt (base ∘ f) x) :
      ContinuousAt f x ↔ ContinuousAt (fun y ↦ ((f y).base, coord i (f y))) x := by
    rw [isEmbedding_point.isInducing.continuousAt_iff,
      e.continuousAt_iff_continuousAt_comp_left, he]
    exact hb.preimage_mem_nhds ((L.domain i).isOpen.mem_nhds hi)
  exact ⟨fun h ↦
    let hb := continuous_base.continuousAt.comp h
    ⟨hb, ((aux hb).mp h).snd⟩, fun ⟨hb, hc⟩ ↦ (aux hb).mpr (hb.prodMk hc)⟩

theorem continuousAt_coord {r : L.Root s hn hs} {i : ι} (hi : r.base ∈ L.domain i) :
    ContinuousAt (coord i) r := by
  exact ((continuousAt_iff (f := id) (x := r) hi).mp continuousAt_id).2

instance instT2Space [T2Space M] : T2Space (L.Root s hn hs) := by
  refine t2Space_iff_disjoint_nhds.mpr fun r t h ↦ ?_
  by_cases hb : r.base = t.base
  · have hr := L.mem_domain r.base
    have ht : t.base ∈ L.domain (L.indexAt r.base) := hb ▸ L.mem_domain t.base
    have hne : coord (L.indexAt r.base) r ≠ coord (L.indexAt r.base) t := by
      rw [coord_indexAt, hb, coord_indexAt]
      exact fun he ↦ h (Root.ext hb he)
    exact (continuousAt_coord hr (r := r)).disjoint (disjoint_nhds_nhds.mpr hne)
      (continuousAt_coord ht)
  · exact (continuous_base.continuousAt (x := r)).disjoint
      (disjoint_nhds_nhds.mpr hb) continuous_base.continuousAt

instance instNonempty [Nonempty M] : Nonempty (L.Root s hn hs) := by
  obtain ⟨y⟩ := ‹Nonempty M›
  obtain ⟨r, _⟩ := surjective_base (hn := hn) (hs := hs) y
  exact ⟨r⟩

end Root
end ComplexGeometry.LineCocycle

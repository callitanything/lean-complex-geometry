module

public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Finite tubes for a homotopy over a compact set
-/

public section

open Filter Set
open scoped Topology

namespace ComplexGeometry

/-- Near a fixed time one finite partition of unity works for a whole
time interval, including at the boundary of the supports. -/
theorem exists_partition_homotopy_tubes {D B ι : Type*} [TopologicalSpace D]
    [NormalSpace D] [ParacompactSpace D] [T2Space D] [TopologicalSpace B]
    {K : Set D} (hK : IsCompact K) (U : ι → Set B) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ b, ∃ i, b ∈ U i) {H : ℝ → D → B} (hH : Continuous (Function.uncurry H))
    (t : ℝ) :
    ∃ (ε : ℝ) (_ : 0 < ε) (n : ℕ) (i : Fin n → ι) (p : PartitionOfUnity (Fin n) D K),
      ∀ j x, x ∈ tsupport (p j) → ∀ s : ℝ, |s - t| < ε → H s x ∈ U (i j) := by
  classical
  have hlocal (x : D) : ∃ (i : ι) (ε : ℝ) (V : Set D), 0 < ε ∧ IsOpen V ∧ x ∈ V ∧
      ∀ s ∈ Metric.ball t ε, ∀ y ∈ V, H s y ∈ U i := by
    obtain ⟨i, hi⟩ := hc (H t x)
    have hN : Function.uncurry H ⁻¹' U i ∈ 𝓝 (t, x) :=
      ((ho i).preimage hH).mem_nhds hi
    obtain ⟨A, hA, V, hV, hAV⟩ := mem_nhds_prod_iff.mp hN
    obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.mp hA
    obtain ⟨W, hWV, hWo, hxW⟩ := mem_nhds_iff.mp hV
    refine ⟨i, ε, W, hε, hWo, hxW, ?_⟩
    intro s hs y hy
    exact hAV (show (s, y) ∈ A ×ˢ V from ⟨hεA hs, hWV hy⟩)
  choose idx rad V hpos hopen hmem htube using hlocal
  obtain ⟨T, hTK, hcover⟩ := hK.elim_nhds_subcover V
    (fun x hx ↦ (hopen x).mem_nhds (hmem x))
  let n := Fintype.card ↥T
  let e : ↥T ≃ Fin n := Fintype.equivFin ↥T
  let W (j : Fin n) : Set D := V (e.symm j).val
  have hWopen : ∀ j, IsOpen (W j) := fun j ↦ hopen _
  have hWcover : K ⊆ ⋃ j, W j := by
    intro x hx
    obtain ⟨z, hzT, hxV⟩ := mem_iUnion₂.mp (hcover hx)
    refine mem_iUnion.mpr ⟨e ⟨z, hzT⟩, ?_⟩
    simpa [W] using hxV
  obtain ⟨p, hp⟩ := PartitionOfUnity.exists_isSubordinate hK.isClosed W hWopen hWcover
  have hN : (⋂ j : Fin n, Metric.ball t (rad (e.symm j).val)) ∈ 𝓝 t := by
    rw [Filter.iInter_mem]
    intro j
    exact Metric.ball_mem_nhds t (hpos _)
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨ε, hε, n, (fun j ↦ idx (e.symm j).val), p, ?_⟩
  intro j x hx s hs
  apply htube (e.symm j).val s ?_ x (hp j hx)
  have hs' : s ∈ Metric.ball t ε := by simpa [Metric.mem_ball, Real.dist_eq] using hs
  exact mem_iInter.mp (hεN hs') j

end ComplexGeometry

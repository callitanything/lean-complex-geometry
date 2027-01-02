module

public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
public import ComplexGeometry.Manifold.VectorBundle.ZeroSet.ChartDegree

/-!
# A small chart about a prescribed point
-/

@[expose] public noncomputable section

open Set Bundle Metric Topology TauCeti
namespace ComplexGeometry.SurfaceAnalysis

variable {M : Type} [TopologicalSpace M]
set_option maxHeartbeats 660000

theorem small_chart (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace V M] (p : M) {A : Set M} (ha : A ∈ 𝓝 p) :
    ∃ U : TopologicalSpace.Opens M, (U : Set M) ⊆ A ∧ Nonempty (V ≃ₜ U) := by
  let c := chartAt V p
  have hc : c p ∈ c.target := mem_chart_target V p
  have ha' : c.symm ⁻¹' A ∈ 𝓝 (c p) :=
    (c.continuousAt_symm hc).preimage_mem_nhds (by rwa [c.left_inv (mem_chart_source V p)])
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (c.open_target.mem_nhds hc) ha')
  let u : OpenPartialHomeomorph V V := OpenPartialHomeomorph.univBall (c p) r
  have hu (z : V) : u z ∈ c.target ∩ c.symm ⁻¹' A := by
    apply hsub
    rw [← OpenPartialHomeomorph.univBall_target (c p) hr]
    exact u.map_source (by simp [u])
  have hj : IsOpenEmbedding (u.trans c.symm) := by
    apply OpenPartialHomeomorph.isOpenEmbedding
    rw [OpenPartialHomeomorph.trans_source]
    exact Set.eq_univ_of_forall fun z ↦ ⟨by simp [u],(hu z).1⟩
  refine ⟨⟨_,hj.isOpen_range⟩,?_,⟨hj.toIsEmbedding.toHomeomorph⟩⟩
  rintro _ ⟨z,rfl⟩
  exact (hu z).2

end ComplexGeometry.SurfaceAnalysis

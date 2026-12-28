module

public import ComplexGeometry.Manifold.UpperHalfPlane.UpperAtlas
public import ComplexGeometry.Manifold.UpperHalfPlane.DiscDeveloping
public import ComplexGeometry.Topology.Covering.Quotient.FlatPrincipal
public import ComplexGeometry.Topology.Period.Path.LocalPeriod
public import ComplexGeometry.Topology.Period.Character.CoverPeriod

/-!
# A developing map and the global log-height character
-/

@[expose] public noncomputable section

open Function Set Filter
open scoped Topology Manifold ContDiff

namespace ComplexGeometry.UpperAtlas

variable {X E I : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace I] [ChartedSpace I X] {C : ModelWithCorners ℂ E I}
  (D : UpperAtlas C X)

theorem flat : FlatPrincipal D.core := ⟨fun _ _ _ _ _ g h ↦ mul_assoc g h _⟩

abbrev Total := D.flat.Total
abbrev proj : D.Total → X := D.flat.proj

theorem quotient : IsQuotientCoveringMap D.proj RealUpperAffine := D.flat.quotient

def develop (z : D.Total) : ℂ :=
  (D.flat.coord (D.proj z) z).act (D.w (D.proj z) (D.proj z))

theorem develop_eq (z : D.Total) {i : X} (hi : D.proj z ∈ D.domain i) :
    D.develop z = (D.flat.coord i z).act (D.w i (D.proj z)) := by
  have hc : D.flat.coord i z = D.flat.coord (D.proj z) z * D.change (D.proj z) i (D.proj z) :=
    D.flat.coord_change z (i := D.proj z) (j := i) (D.mem _) hi
  rw [hc, RealUpperAffine.act_mul, ← (D.change_germ (D.mem _) hi).self_of_nhds]
  rfl

theorem develop_local (z : D.Total) {i : X} (hi : D.proj z ∈ D.domain i) :
    ∀ᶠ y in 𝓝 z, D.develop y = (D.flat.coord i z).act (D.w i (D.proj y)) := by
  have h := D.quotient.continuous.continuousAt.preimage_mem_nhds ((D.isOpen i).mem_nhds hi)
  filter_upwards [h, D.flat.coord_eventually z (i := i) hi] with y hy hh
  rw [D.develop_eq y (i := i) hy, hh]

theorem develop_pos (z : D.Total) : 0 < (D.develop z).im := by
  rw [develop, RealUpperAffine.act_im]
  exact mul_pos (RealUpperAffine.pos _) (D.pos _ _ (D.mem _))

theorem develop_smul (g : RealUpperAffine) (z : D.Total) :
    D.develop (g • z) = g.act (D.develop z) := by
  have he : D.proj (g • z) = D.proj z := D.quotient.map_smul g
  rw [develop, he, D.flat.coord_smul z g (i := D.proj z) (D.mem _), RealUpperAffine.act_mul]
  rfl

theorem develop_holomorphic (z : D.Total) :
    ∃ v : X → ℂ, ContMDiffAt C 𝓘(ℂ, ℂ) ∞ v (D.proj z) ∧
      ∀ᶠ y in 𝓝 z, D.develop y = v (D.proj y) := by
  let i := D.proj z
  refine ⟨(D.flat.coord i z).act ∘ D.w i, ?_, D.develop_local z (D.mem _)⟩
  have h : ContDiff ℂ ∞ (D.flat.coord i z).act :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  exact h.contMDiff.contMDiffAt.comp _ (D.holomorphic i i (D.mem i))

def potential (z : D.Total) : ℝ := Real.log (D.develop z).im

theorem potential_smul (g : RealUpperAffine) (z : D.Total) :
    D.potential (g • z) = Real.log g.a + D.potential z := by
  rw [potential, D.develop_smul, RealUpperAffine.act_log _ (D.develop_pos z)]
  rfl

theorem potential_local (z : D.Total) {i : X} (hi : D.proj z ∈ D.domain i) :
    ∃ r : ℝ, ∀ᶠ y in 𝓝 z, D.potential y = r + Real.log (D.w i (D.proj y)).im := by
  refine ⟨Real.log (D.flat.coord i z).a, ?_⟩
  filter_upwards [D.develop_local z hi,
    D.quotient.continuous.continuousAt.preimage_mem_nhds ((D.isOpen i).mem_nhds hi)] with y hy hm
  rw [potential, hy, RealUpperAffine.act_log _ (D.pos i (D.proj y) hm)]

end ComplexGeometry.UpperAtlas

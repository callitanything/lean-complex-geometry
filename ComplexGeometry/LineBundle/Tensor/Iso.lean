module

public import ComplexGeometry.LineBundle.Presentation

/-!
# Tensor products, powers and canonical identifications of line bundles
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι κ ν : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ} {N : LineCocycle E M ν}
  {ο : Type*} {P : LineCocycle E M ο}

/-- Tensor product of two isomorphisms, without requiring a common atlas. -/
def Iso.tensor (e : L.Iso K) (f : N.Iso P) : (L.tensor N).Iso (K.tensor P) where
  hom := ⟨fun x ↦ e.hom.val x * f.hom.val x, by
    have hs := ((L.homLine K).tensorSections (N.homLine P) e.hom f.hom).property
    apply ((L.tensor N).homLine (K.tensor P)).mem_sections_iff_at_index.mpr
    intro x
    have hh := ((L.homLine K).tensor (N.homLine P)).mem_sections_iff_at_index.mp hs x
    apply hh.congr_of_eventuallyEq
    filter_upwards [] with y
    change ((L.tensor N).homLine (K.tensor P)).coeff (fun z ↦ e.hom.val z * f.hom.val z)
      (((L.tensor N).homLine (K.tensor P)).indexAt x) y =
      ((L.homLine K).tensor (N.homLine P)).coeff (fun z ↦ e.hom.val z * f.hom.val z)
        (((L.homLine K).tensor (N.homLine P)).indexAt x) y
    simp only [LineCocycle.homLine, LineCocycle.coeff, LineCocycle.tensor,
      LineCocycle.power, zpow_neg, zpow_one, mul_inv_rev]
    ring
  ⟩
  ne_zero x := mul_ne_zero (e.ne_zero x) (f.ne_zero x)

/-- Every integral power of an isomorphism is an isomorphism. -/
def Iso.power (e : L.Iso K) (m : ℤ) : (L.power m).Iso (K.power m) where
  hom := ⟨fun x ↦ e.hom.val x ^ m, by
    have hs := (L.homLine K).zpow_mem_power e.hom.property e.ne_zero m
    apply ((L.power m).homLine (K.power m)).mem_sections_iff_at_index.mpr
    intro x
    have hh := ((L.homLine K).power m).mem_sections_iff_at_index.mp hs x
    apply hh.congr_of_eventuallyEq
    filter_upwards [] with y
    simp only [LineCocycle.homLine, LineCocycle.coeff, LineCocycle.tensor,
      LineCocycle.power, zpow_neg, zpow_one, Pi.pow_apply, mul_zpow, inv_zpow]
  ⟩
  ne_zero x := zpow_ne_zero _ (e.ne_zero x)

variable (L K N)

/-- Reassociation of the tensor factors preserves stored values. -/
def tensorAssoc : ((L.tensor K).tensor N).Iso (L.tensor (K.tensor N)) :=
  isoOfFactorEq _ _ (by
    intro x
    filter_upwards [] with y
    simp only [tensor]
    ring
  )

/-- Exchange two tensor factors. -/
def tensorComm : (L.tensor K).Iso (K.tensor L) :=
  isoOfFactorEq _ _ (by
    intro x
    filter_upwards [] with y
    simp only [tensor]
    ring
  )

/-- Remove the trivial line in the left factor. -/
def trivialTensor : ((trivial E M).tensor L).Iso L :=
  isoOfFactorEq _ _ (by
    intro x
    filter_upwards [] with y
    simp [tensor, trivial]
  )

/-- Remove the trivial line in the right factor. -/
def tensorTrivial : (L.tensor (trivial E M)).Iso L :=
  isoOfFactorEq _ _ (by
    intro x
    filter_upwards [] with y
    simp [tensor, trivial]
  )

/-- Powers add under tensor product, including negative exponents. -/
def powerAddIso (m n : ℤ) : ((L.power m).tensor (L.power n)).Iso (L.power (m + n)) :=
  isoOfFactorEq _ _ (by
    intro x
    filter_upwards [(L.domain (L.indexAt x)).isOpen.mem_nhds (L.mem_domain x)] with y hy
    change L.factor (L.indexAt y) (L.indexAt x) y ^ m *
      L.factor (L.indexAt y) (L.indexAt x) y ^ n =
      L.factor (L.indexAt y) (L.indexAt x) y ^ (m + n)
    exact (zpow_add₀ (L.factor_ne_zero (L.mem_domain y) hy) m n).symm
  )

/-- The zeroth power has its tautological frame. -/
def powerZeroIso : (L.power 0).Iso (trivial E M) :=
  isoOfFactorEq _ _ (by
    intro x
    filter_upwards [] with y
    simp [power, trivial]
  )

/-- Pair a line with its dual. -/
def dualTensor : (L.homLine L).Iso (trivial E M) :=
  isoOfFactorEq _ _ (by
    intro x
    filter_upwards [(L.domain (L.indexAt x)).isOpen.mem_nhds (L.mem_domain x)] with y hy
    have hn := L.factor_ne_zero (L.mem_domain y) hy
    simp [homLine, tensor, power, trivial, hn]
  )

end ComplexGeometry.LineCocycle

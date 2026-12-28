module

public import ComplexGeometry.LineBundle.Tensor.Iso

/-!
# Distributing a tensor power over two line bundles
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι κ ν : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  (L : LineCocycle E M ι) (K : LineCocycle E M κ) {N : LineCocycle E M ν}

/-- The comparison preserves values in the preferred frames. -/
def tensorPowerIso (m : ℤ) :
    ((L.power m).tensor (K.power m)).Iso ((L.tensor K).power m) :=
  isoOfFactorEq _ _ (by
    intro x
    filter_upwards [] with y
    change L.factor (L.indexAt y) (L.indexAt x) y ^ m *
      K.factor (K.indexAt y) (K.indexAt x) y ^ m =
      (L.factor (L.indexAt y) (L.indexAt x) y * K.factor (K.indexAt y) (K.indexAt x) y) ^ m
    exact (mul_zpow _ _ _).symm
  )

@[simp] theorem tensorPowerIso_hom_apply (m : ℤ) (x : M) :
    (L.tensorPowerIso K m).hom.val x = 1 := by
  rfl

variable {L K}

/-- Distribute a power and then use the specified isomorphism. -/
def Iso.ofTensorPower (φ : (L.tensor K).Iso N) (m : ℤ) :
    ((L.power m).tensor (K.power m)).Iso (N.power m) :=
  (L.tensorPowerIso K m).trans (φ.power m)

theorem Iso.ofTensorPower_apply (φ : (L.tensor K).Iso N) (m : ℤ) (x : M) :
    (φ.ofTensorPower m).hom.val x = φ.hom.val x ^ m := by
  simp [Iso.ofTensorPower, Iso.trans_hom_apply, tensorPowerIso, isoOfFactorEq, Iso.power]

end ComplexGeometry.LineCocycle

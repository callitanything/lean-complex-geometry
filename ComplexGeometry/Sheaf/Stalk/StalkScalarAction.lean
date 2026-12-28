module

public import ComplexGeometry.Sheaf.InverseImage.Germ.GermProduct

/-!
# The stalk of a holomorphic module as a module over the local ring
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
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

open scoped moduleStalk

theorem exists_two_scalars_moduleGerm (u w : holomorphicGerms E x) (v : moduleStalk A x) :
    ∃ (U : Opens M) (hx : x ∈ U) (f g : HolomorphicFunction E U) (a : A.val.obj (op U)),
      ofOpen E hx f = u ∧ ofOpen E hx g = w ∧ moduleGerm A hx a = v := by
  obtain ⟨U,hx,f,a,rfl,rfl⟩ := exists_scalar_moduleGerm u v
  obtain ⟨V,i,hy,g,rfl⟩ := exists_ofOpen w hx
  exact ⟨V,hy,holomorphicRestrict i f,g,rst A i a,ofOpen_restrict i hy f,rfl,
    moduleGerm_res i hy a⟩

theorem exists_scalar_two_moduleGerms (u : holomorphicGerms E x) (v w : moduleStalk A x) :
    ∃ (U : Opens M) (hx : x ∈ U) (f : HolomorphicFunction E U) (a b : A.val.obj (op U)),
      ofOpen E hx f = u ∧ moduleGerm A hx a = v ∧ moduleGerm A hx b = w := by
  obtain ⟨U,hx,f,a,rfl,rfl⟩ := exists_scalar_moduleGerm u v
  obtain ⟨V,i,hy,b,rfl⟩ := exists_moduleGerm w hx
  exact ⟨V,hy,holomorphicRestrict i f,rst A i a,b,ofOpen_restrict i hy f,
    moduleGerm_res i hy a,rfl⟩

instance moduleStalkGermModule : Module (holomorphicGerms E x) (moduleStalk A x) where
  one_smul v := by
    obtain ⟨U,_,hx,a,rfl⟩ := exists_moduleGerm v (show x ∈ (⊤ : Opens M) from trivial)
    rw [← map_one (ofOpen E hx),ofOpen_smul_moduleGerm,one_smul]
  mul_smul u w v := by
    obtain ⟨U,hx,f,g,a,rfl,rfl,rfl⟩ := exists_two_scalars_moduleGerm u w v
    rw [← map_mul,ofOpen_smul_moduleGerm,ofOpen_smul_moduleGerm,ofOpen_smul_moduleGerm,
      mul_smul]
  smul_zero u := by
    obtain ⟨U,_,hx,f,rfl⟩ := exists_ofOpen u (show x ∈ (⊤ : Opens M) from trivial)
    rw [← map_zero (moduleGerm A hx),ofOpen_smul_moduleGerm,smul_zero]
  smul_add u v w := by
    obtain ⟨U,hx,f,a,b,rfl,rfl,rfl⟩ := exists_scalar_two_moduleGerms u v w
    rw [← map_add,ofOpen_smul_moduleGerm,smul_add,map_add,ofOpen_smul_moduleGerm,
      ofOpen_smul_moduleGerm]
  add_smul u w v := by
    obtain ⟨U,hx,f,g,a,rfl,rfl,rfl⟩ := exists_two_scalars_moduleGerm u w v
    rw [← map_add,ofOpen_smul_moduleGerm,add_smul,map_add,ofOpen_smul_moduleGerm,
      ofOpen_smul_moduleGerm]
  zero_smul v := by
    obtain ⟨U,_,hx,a,rfl⟩ := exists_moduleGerm v (show x ∈ (⊤ : Opens M) from trivial)
    rw [← map_zero (ofOpen E hx),ofOpen_smul_moduleGerm,zero_smul,map_zero]

theorem moduleStalkMap_smul (φ : A ⟶ B) (u : holomorphicGerms E x) (v : moduleStalk A x) :
    moduleStalkMap x φ (u • v) = u • moduleStalkMap x φ v := by
  obtain ⟨U,hx,f,a,rfl,rfl⟩ := exists_scalar_moduleGerm u v
  rw [ofOpen_smul_moduleGerm,moduleStalkMap_germ,moduleStalkMap_germ,ofOpen_smul_moduleGerm]
  exact congrArg _ (map_smul (φ.val.app (op U)).hom
    (show Coeff (holomorphicStructureSheaf E M) U from f) a)

theorem constants_smul_moduleStalk (c : ℂ) (v : moduleStalk A x) :
    constants E x c • v = c • v := by
  obtain ⟨U,_,hx,a,rfl⟩ := exists_moduleGerm v (show x ∈ (⊤ : Opens M) from trivial)
  let f : HolomorphicFunction E U := ⟨fun _ ↦ c,contMDiff_const⟩
  have he : ofOpen E hx f = constants E x c := by
    apply (ofFun_eq_iff (contMDiffAt_extend f hx) (contMDiffAt_const (c := c))).mpr
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    exact extend_apply f hy
  rw [← he,ofOpen_smul_moduleGerm]
  exact moduleGerm_scalarEnd hx c a

end ComplexGeometry

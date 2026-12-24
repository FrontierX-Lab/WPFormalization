import Papers.WP.Proof.RandomGeometry.V5BCNative.InfiniteGraftBorel.Algebra
import Mathlib.Logic.Encodable.Basic

/-! Fixed countable enumeration of ALL actual real-leaf folds. Its algebraic
closure is the SAME graftHolonomyGroup, without a topological replacement. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.InfiniteGraftBorel
open MeasureTheory Set Common VertexRoot RootForestGeometry CanonicalGraftAtlas GraftRealizationProposal
open WP.V5.Brownian.BC.Geometry WP.V5.Local StarAddressCompletion

@[instance_reducible] def addressEncoding (p : PatchShape) : Encodable (VertexAddress p) := Encodable.ofCountable _

def generatorTable (p : PatchShape) (d : Fibre p) (n : ℕ) : PSL2 :=
  match @Encodable.decode (VertexAddress p) (addressEncoding p) n with
  | none => 1
  | some a => generatorAt p d a

theorem generatorTable_encode (p : PatchShape) (d : Fibre p) (a : VertexAddress p) :
    generatorTable p d (@Encodable.encode (VertexAddress p) (addressEncoding p) a)=generatorAt p d a := by
  simp only [generatorTable,Encodable.encodek]

@[fun_prop] theorem measurable_generatorTable (p : PatchShape) (n : ℕ) :
    Measurable (fun d : Fibre p => generatorTable p d n) := by
  cases h : @Encodable.decode (VertexAddress p) (addressEncoding p) n with
  | none => simpa only [generatorTable,h] using (measurable_const : Measurable (fun _ : Fibre p => (1:PSL2)))
  | some a => simpa only [generatorTable,h] using measurable_generatorAt p a

theorem canonical_holonomy_eq_table (p : PatchShape) (d : Fibre p) :
    graftHolonomyGroup (canonicalGraftAtlas (fibreGraft p d))=
      Subgroup.closure (Set.range (generatorTable p d)) := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro a ⟨v,hv,rfl⟩
    have he : generatorAt p d (vertexAddress (fibreGraft p d) v)=
        graftFoldGenerator (canonicalGraftAtlas (fibreGraft p d)) v := by
      cases v with
      | inl i => exact generator_left_fold p d i hv
      | inr v => exact generator_right_fold p d v.1 v.2 hv
    apply Subgroup.subset_closure
    refine ⟨@Encodable.encode (VertexAddress p) (addressEncoding p)
      (vertexAddress (fibreGraft p d) v),?_⟩
    rw [generatorTable_encode,he]
  · apply (Subgroup.closure_le _).mpr
    rintro a ⟨n,rfl⟩
    cases h : @Encodable.decode (VertexAddress p) (addressEncoding p) n with
    | none =>
      simp only [generatorTable,h]
      exact (graftHolonomyGroup _).one_mem
    | some a =>
      simp only [generatorTable,h]
      exact generatorAt_mem_holonomy p d a

def rawGeneratorTable (d : InfiniteStarSeed) (n : ℕ) : PSL2 := generatorTable d.1 d.2 n

@[fun_prop] theorem measurable_rawGeneratorTable (n : ℕ) :
    Measurable (fun d : InfiniteStarSeed => rawGeneratorTable d n) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  exact measurable_generatorTable p n

theorem raw_holonomy_eq_table (d : InfiniteStarSeed) :
    graftHolonomyGroup (canonicalGraftAtlas (infiniteGraftedData d))=
      Subgroup.closure (Set.range (rawGeneratorTable d)) := by
  rcases d with ⟨p,d⟩
  exact canonical_holonomy_eq_table p d

end WP.V5.Brownian.BC.InfiniteGraftBorel

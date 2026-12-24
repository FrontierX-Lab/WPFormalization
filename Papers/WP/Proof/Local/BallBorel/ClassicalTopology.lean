import Papers.WP.Proof.Local.BallBorel.GeneratedSurface

/-! A normal classical fact about the fixed actual Fell/Chabauty carrier,
kept independent of any selected configuration map or statistical conclusion. -/

noncomputable section
namespace WP.V5.Local.BallBorel.ClassicalTopology
open WP.V5.Local.Representation WP.V5.Local TopologicalSpace Set
open scoped MatrixGroups Topology

set_option maxHeartbeats 800000 in
/-- Cornulier, AGT 11 (2011), introduction p. 2007 and section 2.1 p. 2011:
for a locally compact Hausdorff second-countable group the closed-subgroup
Chabauty carrier is compact metrizable, hence second countable. The topology
here is exactly the fixed hit-open/miss-compact topology; no instance is chosen
as an arbitrary decoding or observation field. -/
theorem secondCountableSubgroupState : SecondCountableTopology SubgroupState := by
  classical
  let B := countableBasis PSL2
  let V := {U : Set PSL2 // U ∈ B}
  let Vc := {v : V // IsCompact (closure v.val)}
  let _ : Countable V := (countable_countableBasis PSL2).to_subtype
  let closedUnion (F : Finset Vc) : Set PSL2 := ⋃ v ∈ F, closure v.val.val
  let S : Set (Set SubgroupState) :=
    range (fun v : V => hit v.val) ∪ range (fun F : Finset Vc => miss (closedUnion F))
  have hB : IsTopologicalBasis B := isBasis_countableBasis PSL2
  have hS : S.Countable := (countable_range _).union (countable_range _)
  have hK (F : Finset Vc) : IsCompact (closedUnion F) :=
    F.isCompact_biUnion (fun v _ => v.property)
  have hSub : S ⊆ chabautySubbasis := by
    rintro _ (⟨v,rfl⟩ | ⟨F,rfl⟩)
    · exact Or.inl ⟨v.val,hB.isOpen v.property,rfl⟩
    · exact Or.inr ⟨closedUnion F,hK F,rfl⟩
  have hopenHit (v : V) : @IsOpen SubgroupState (generateFrom S) (hit v.val) :=
    isOpen_generateFrom_of_mem (Or.inl ⟨v,rfl⟩)
  have hopenMiss (F : Finset Vc) : @IsOpen SubgroupState (generateFrom S) (miss (closedUnion F)) :=
    isOpen_generateFrom_of_mem (Or.inr ⟨F,rfl⟩)
  refine ⟨S,hS,?_⟩
  change generateFrom chabautySubbasis = generateFrom S
  refine le_antisymm (generateFrom_anti hSub) (le_generateFrom_iff_subset_isOpen.mpr ?_)
  rintro _ (⟨U,hU,rfl⟩ | ⟨K,hcompact,rfl⟩)
  · have hEq : hit U = ⋃ v : {v : V // v.val ⊆ U}, hit v.val.val := by
      ext Γ
      rw [mem_iUnion]
      constructor
      · rintro ⟨x,hx,hxU⟩
        obtain ⟨v,hv,hxv,hvU⟩ := hB.exists_subset_of_mem_open hxU hU
        exact ⟨⟨⟨v,hv⟩,hvU⟩,⟨x,hx,hxv⟩⟩
      · rintro ⟨v,x,hx,hxv⟩
        exact ⟨x,hx,v.property hxv⟩
    rw [hEq]
    let _ : TopologicalSpace SubgroupState := generateFrom S
    exact isOpen_iUnion (fun v : {v : V // v.val ⊆ U} => hopenHit v.val)
  · have hEq : miss K = ⋃ F : {F : Finset Vc // K ⊆ closedUnion F},
        miss (closedUnion F.val) := by
      ext Γ
      rw [mem_iUnion]
      constructor
      · intro hΓ
        have hDis : Disjoint (Γ.group : Set PSL2) K := hΓ
        have hKC : K ⊆ (Γ.group : Set PSL2)ᶜ := by
          intro x hx hxΓ
          exact disjoint_left.mp hDis hxΓ hx
        obtain ⟨U,hU,hKU,hUΓ,hcU⟩ := exists_open_between_and_isCompact_closure
          hcompact Γ.closedGroup.isClosed'.isOpen_compl hKC
        let L : Set Vc := {v | v.val.val ⊆ U}
        have hCover : K ⊆ ⋃ v ∈ L, v.val.val := by
          intro x hx
          obtain ⟨v,hv,hxv,hvU⟩ := hB.exists_subset_of_mem_open (hKU hx) hU
          let v' : Vc := ⟨⟨v,hv⟩,hcU.of_isClosed_subset isClosed_closure (closure_mono hvU)⟩
          exact mem_iUnion.mpr ⟨v',mem_iUnion.mpr ⟨hvU,hxv⟩⟩
        obtain ⟨L',hL',hF,hCover'⟩ := hcompact.elim_finite_subcover_image
          (b := L) (c := fun v => v.val.val) (fun v _ => hB.isOpen v.val.property) hCover
        let F := hF.toFinset
        have hCover'' : K ⊆ closedUnion F := by
          intro x hx
          obtain ⟨v,hv,hxv⟩ := mem_iUnion₂.mp (hCover' hx)
          exact mem_iUnion₂.mpr ⟨v,hF.mem_toFinset.mpr hv,subset_closure hxv⟩
        refine ⟨⟨F,hCover''⟩,disjoint_left.mpr ?_⟩
        intro x hxΓ hxF
        obtain ⟨v,hv,hxv⟩ := mem_iUnion₂.mp hxF
        have hvU : v.val.val ⊆ U := hL' (hF.mem_toFinset.mp hv)
        exact (hUΓ (closure_mono hvU hxv)) hxΓ
      · rintro ⟨F,hF⟩
        exact disjoint_left.mpr (fun _ hxΓ hxK => disjoint_left.mp hF hxΓ (F.property hxK))
    rw [hEq]
    let _ : TopologicalSpace SubgroupState := generateFrom S
    exact isOpen_iUnion (fun F : {F : Finset Vc // K ⊆ closedUnion F} => hopenMiss F.val)

end WP.V5.Local.BallBorel.ClassicalTopology

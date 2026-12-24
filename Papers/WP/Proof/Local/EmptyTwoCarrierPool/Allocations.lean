import Papers.WP.Proof.Local.FullTwoCarrierMatching.EmptyData
import Papers.WP.Proof.Local.TwoRootCatalogue.Roots

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal
namespace WP.V5.Stage1.EmptyPairPool
open WP.External WP.V5.Local WP.V5.SourceUnbox WP.V5.Stage1.FullJointMatching
open WP.V5.Stage1.RootedMatchingIndex
variable {n r k1 k2:ℕ}(D:MulticurveCutData n r)(rho:Fin 2→Fin D.components)
 (p:FullSlotPattern (k1+k2))(hEmpty:p.blocks=∅)

/-- Independent TWO genus indices, original cusp labels, physical edge
order and a WHOLE actual rooted cut matching. No count/equality result field. -/
abbrev AllocationMatches:Type:=
  Σh0:ℕ,Σh1:ℕ,Σcs:Fin n→Fin 2,
    Σe:Fin r≃Fin (Fintype.card (EmptyPair p)),
      RootedMatching D (@emptyNominalCut n r k1 k2 p hEmpty e h0 h1 cs) rho (fun i:Fin 2=>i)

def toAllocation (M:EmptyMatching D (rho 0) (rho 1) p hEmpty):
    AllocationMatches D rho p hEmpty:=
  ⟨D.genus (rho 0),D.genus (rho 1),M.1,M.2.1,M.2.2.val,by
    intro i
    fin_cases i
    · exact M.2.2.property.1
    · exact M.2.2.property.2⟩

theorem toAllocation_injective:Function.Injective (toAllocation D rho p hEmpty):=by
  intro M N h
  have hcs:M.1=N.1:=congrArg (fun a:AllocationMatches D rho p hEmpty=>a.2.2.1) h
  have he:M.2.1=N.2.1:=congrArg (fun a:AllocationMatches D rho p hEmpty=>a.2.2.2.1) h
  have hv:emptyVertex D (rho 0) (rho 1) p hEmpty M=emptyVertex D (rho 0) (rho 1) p hEmpty N:=
    congrArg (fun a:AllocationMatches D rho p hEmpty=>
      (show Fin D.components≃Fin 2 from a.2.2.2.2.val.vertexEquiv)) h
  have hf:emptyFlip D (rho 0) (rho 1) p hEmpty M=emptyFlip D (rho 0) (rho 1) p hEmpty N:=
    congrArg (fun a:AllocationMatches D rho p hEmpty=>a.2.2.2.2.val.flip) h
  exact emptyMatching_data_ext D (rho 0) (rho 1) p hEmpty M N hcs he hv hf

/-- The whole original isomorphism itself forces both selected genera;
there is no extra genus-index multiplicity. -/
theorem toAllocation_surjective:Function.Surjective (toAllocation D rho p hEmpty):=by
  rintro ⟨h0,h1,cs,e,I,hI⟩
  have hg0:h0=D.genus (rho 0):=by
    have h:=I.genus_eq (rho 0)
    rw [hI 0] at h
    change (if (0:Fin 2)=0 then h0 else h1)=D.genus (rho 0) at h
    exact (ite_eq_left rfl).symm.trans h
  have hg1:h1=D.genus (rho 1):=by
    have h:=I.genus_eq (rho 1)
    rw [hI 1] at h
    change (if (1:Fin 2)=0 then h0 else h1)=D.genus (rho 1) at h
    exact (ite_eq_right (by decide:(1:Fin 2)≠0)).symm.trans h
  cases hg0
  cases hg1
  exact ⟨⟨cs,e,I,hI 0,hI 1⟩,rfl⟩

/-- Full actual b=0 data equals the independent genus/cusp/edge/whole-I
inventory. This is a genuine equivalence, with both roots ORDERED. -/
def allocationMatchingEquiv:
    EmptyMatching D (rho 0) (rho 1) p hEmpty≃AllocationMatches D rho p hEmpty:=
  Equiv.ofBijective (toAllocation D rho p hEmpty)
    ⟨toAllocation_injective D rho p hEmpty,toAllocation_surjective D rho p hEmpty⟩

/-- Arbitrary NN weights are transported exactly, not via a cardinal bound. -/
theorem allocation_weighted_NN (w:AllocationMatches D rho p hEmpty→ℝ≥0∞):
    (∑'M:EmptyMatching D (rho 0) (rho 1) p hEmpty,w (toAllocation D rho p hEmpty M))=
      ∑'a:AllocationMatches D rho p hEmpty,w a:=
  Equiv.tsum_eq (allocationMatchingEquiv D rho p hEmpty) w

end WP.V5.Stage1.EmptyPairPool

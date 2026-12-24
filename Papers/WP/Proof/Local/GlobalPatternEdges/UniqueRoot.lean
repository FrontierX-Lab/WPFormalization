import Papers.WP.Proof.Local.GlobalPatternEdges.Budgets
import Papers.WP.Proof.Local.CarrierRootAutomorphisms.DoubleStar
import Papers.WP.Proof.Local.EligibleRootProfile.Exterior

/-! The same W.2 budget and uniform large-genus scope make the actual
legitimate root unique, without assuming equal genera or root invariance. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped Classical BigOperators
namespace WP.V5.GlobalEdges
open WP.V5.Stage1.EligibleProfile
open WP.External WP.V5.Local.CutSlot WP.V5.ActualSlots WP.V5.CutSupport WP.V5.CarrierRootAut
variable {n r:ℕ}(D:MulticurveCutData n r)(B g:ℕ)
 (hConn:D.ConnectedWithin Finset.univ)
 (hEuler:(∑v:Fin D.components,D.genus v)+r+1=g+D.components)
 (hLarge:B+2<g)

include hConn hEuler hLarge in
/-- Two distinct roots would both be centres, forcing two components;
the two actual complexity budgets contradict the uniform source genus. -/
theorem legitimate_root_unique (c d:Fin D.components)
 (hc:legitimateRoot D B c)(hd:legitimateRoot D B d) : c=d := by
 by_contra hcd
 have hv:=double_star_vertices D c d (canonicalLab D c) hcd hc.1 hd.1 hConn
 have hcnt:D.components=2:=by
  have h:=congrArg Finset.card hv
  simpa only [Finset.card_univ,Fintype.card_fin,Finset.card_pair hcd] using h
 have hsum:(∑v:Fin D.components,D.genus v)=D.genus c+D.genus d:=by
  rw [hv,Finset.sum_pair hcd]
 have hrc:=incident_edge_count_le D c (canonicalLab D c) hc.1
 have hrd:=incident_edge_count_le D d (canonicalLab D d) hd.1
 have hbc:=physical_slot_count_le_boundaryCount D c (canonicalLab D c)
 have hbd:=physical_slot_count_le_boundaryCount D d (canonicalLab D d)
 have hc0:=hc.2
 have hd0:=hd.2
 omega

include hConn hEuler hLarge in
/-- Signed finite sums isolate the SAME actual root, without a sign or
positivity assumption and without a new selection interface. -/
theorem legitimate_root_sum {V:Type*}[AddCommMonoid V](value:Fin D.components→V)
 (c:Fin D.components)(hc:legitimateRoot D B c) :
 (∑d:Fin D.components,if legitimateRoot D B d then value d else 0)=value c := by
 rw [Finset.sum_eq_single c]
 · exact ite_eq_left hc
 · intro d _hd hne
   exact ite_eq_right (fun hd=>hne (legitimate_root_unique D B g hConn hEuler hLarge d c hd hc))
 · intro h
   exact False.elim (h (Finset.mem_univ c))

end WP.V5.GlobalEdges

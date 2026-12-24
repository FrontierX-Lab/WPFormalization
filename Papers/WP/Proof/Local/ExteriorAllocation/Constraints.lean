import Papers.WP.Proof.Local.ExteriorAllocation.Vertices
import Papers.WP.Proof.Local.GlobalPatternAllocation.CuspLabels
import Papers.WP.Proof.Local.SlotProof.EdgeCount

/-! Exact signed genus, cusp and stable exterior constraints of (W.7). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped Classical BigOperators
namespace WP.V5.ExteriorSource
open WP.External WP.V5.Local WP.V5.SourceSlotRealization WP.Critical
variable {k:ℕ}(p:SlotPattern k)

theorem source_edge_balance : Fintype.card p.Edge+p.selfPairs=k := by
 have h:=Finset.card_le_card (Finset.subset_univ (p.pairs.biUnion id))
 rw [WP.V5.Local.SlotProof.paired_slot_card] at h
 simp only [Finset.card_univ,Fintype.card_fin] at h
 rw [p.edge_count]
 omega

/-- Source's SIGNED genus sum, with no truncated impossible-prefix branch. -/
theorem exterior_genus_constraint (gen:Fin (Fintype.card (Vertex p))→ℕ)
 (g h0:ℕ)(hroot:gen (root p)=h0) :
 ((∑v:Fin (Fintype.card (Vertex p)),gen v)+Fintype.card p.Edge+1=
   g+Fintype.card (Vertex p)) ↔
 ((∑b:Block p,(gen (outer p b):ℤ))=(g:ℤ)-h0-k+p.selfPairs+p.exteriorCount) := by
 have hs:=sum_root_blocks p gen
 rw [hroot] at hs
 have hv:=source_vertex_count p
 have he:=source_edge_balance p
 rw [←Nat.cast_sum]
 omega

/-- Exact addition form for ALL n, including a>n and n=0. -/
theorem exterior_cusp_constraint (q:Fin (Fintype.card (Vertex p))→ℕ)
 (n a:ℕ)(hroot:q (root p)=a) :
 ((∑v:Fin (Fintype.card (Vertex p)),q v)=n) ↔
 ((∑b:Block p,q (outer p b))+a=n) := by
 have hs:=sum_root_blocks p q
 rw [hroot] at hs
 omega

/-- Each original block retains its FULL positive boundary slot size. -/
theorem exterior_stable_constraint (gen q:Fin (Fintype.card (Vertex p))→ℕ)
 (h0 a:ℕ)(hgen:gen (root p)=h0)(hcusp:q (root p)=a) :
 (∀v,WP.Stable (gen v) (q v+(skeleton p).degree v)) ↔
 (WP.Stable h0 (a+k) ∧∀b:Block p,WP.Stable (gen (outer p b)) (q (outer p b)+b.val.card)) := by
 constructor
 · intro h
   refine ⟨?_,?_⟩
   · simpa only [hgen,hcusp,WP.V5.GlobalAllocation.source_root_degree] using h (root p)
   · intro b
     simpa only [exterior_degree] using h (outer p b)
 · rintro ⟨hr,hout⟩ v
   obtain ⟨w,rfl⟩:=(vertexLab p).surjective v
   cases w with
   | inl u=>
     cases u
     change WP.Stable (gen (root p)) (q (root p)+(skeleton p).degree (root p))
     simpa only [hgen,hcusp,WP.V5.GlobalAllocation.source_root_degree] using hr
   | inr b=>
     change WP.Stable (gen (outer p b)) (q (outer p b)+(skeleton p).degree (outer p b))
     simpa only [exterior_degree] using hout b

end WP.V5.ExteriorSource

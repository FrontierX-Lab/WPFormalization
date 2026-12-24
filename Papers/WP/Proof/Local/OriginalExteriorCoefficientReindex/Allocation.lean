import Papers.WP.Proof.Local.OriginalExteriorCoefficientReindex.BlockData

/-! Two-sided reindexing of ALL original Block-p exterior allocations to
the exact finite coefficient genus family and cusp antidiagonal. Stability,
zero cusp entries and original labels are retained in both directions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical BigOperators
namespace WP.V5.ExteriorSeries
open WP.V5.Local WP.V5.SourceSlotRealization WP.V5.ExteriorSource
variable {k:ℕ}(p:SlotPattern k)(g n h0 a:ℕ)

def numericPairs:Finset ((BlockIndex p→ℕ)×(BlockIndex p→₀ℕ)):=
 ((genusFamily p g h0).product (Finset.finsuppAntidiag Finset.univ (n-a))).filter
   (fun z=>∀i,WP.Stable (z.1 i) (degree p i+z.2 i))
abbrev NumericAllocation:Type:={z//z∈numericPairs p g n h0 a}

theorem numeric_properties (z:NumericAllocation p g n h0 a):
 z.val.1∈genusFamily p g h0 ∧
 z.val.2∈Finset.finsuppAntidiag Finset.univ (n-a) ∧
 ∀i,WP.Stable (z.val.1 i) (degree p i+z.val.2 i):=by
 have h:=Finset.mem_filter.mp z.property
 exact ⟨(Finset.mem_product.mp h.1).1,(Finset.mem_product.mp h.1).2,h.2⟩

def toNumeric (E:ExteriorAllocation p g n h0 a):NumericAllocation p g n h0 a:=by
 let gen:BlockIndex p→ℕ:=fun i=>E.val.1 (blockIndex p i)
 let m:BlockIndex p→₀ℕ:=Finsupp.equivFunOnFinite.symm (fun i=>E.val.2 (blockIndex p i))
 refine ⟨(gen,m),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩⟩
 · apply (mem_genusFamily_iff p g h0 gen).mpr
   have he:(∑b:Block p,(E.val.1 b:ℤ))=(g:ℤ)-h0-k+p.selfPairs+p.exteriorCount:=E.property.2.1
   have hs:(∑i:BlockIndex p,(gen i:ℤ))=∑b:Block p,(E.val.1 b:ℤ):=
     (blockIndex p).sum_comp (fun b=>(E.val.1 b:ℤ))
   rw [hs,card_blocks]
   linear_combination he
 · have hs:(∑i:BlockIndex p,m i)+a=n:=by
     change (∑i:BlockIndex p,E.val.2 (blockIndex p i))+a=n
     rw [(blockIndex p).sum_comp]
     exact E.property.1
   apply Finset.mem_finsuppAntidiag.mpr
   constructor
   · change (∑i:BlockIndex p,m i)=n-a
     omega
   · exact Finset.subset_univ _
 · intro i
   have hi:=E.property.2.2 (blockIndex p i)
   change 2<2*E.val.1 (blockIndex p i)+((blockIndex p i).val.card+E.val.2 (blockIndex p i))
   omega

def fromNumeric (ha:a≤n)(z:NumericAllocation p g n h0 a):ExteriorAllocation p g n h0 a:=by
 let gen:Block p→ℕ:=fun b=>z.val.1 ((blockIndex p).symm b)
 let cusps:Block p→ℕ:=fun b=>z.val.2 ((blockIndex p).symm b)
 have hn:=numeric_properties p g n h0 a z
 refine ⟨(gen,cusps),?_,?_,?_⟩
 · have hm:=(Finset.mem_finsuppAntidiag.mp hn.2.1).1
   change (∑i:BlockIndex p,z.val.2 i)=n-a at hm
   change (∑b:Block p,z.val.2 ((blockIndex p).symm b))+a=n
   rw [(blockIndex p).symm.sum_comp]
   omega
 · have hg:=(mem_genusFamily_iff p g h0 z.val.1).mp hn.1
   change (∑b:Block p,(z.val.1 ((blockIndex p).symm b):ℤ))=
     (g:ℤ)-h0-k+p.selfPairs+p.exteriorCount
   have hsum:(∑b:Block p,(z.val.1 ((blockIndex p).symm b):ℤ))=
       ∑i:BlockIndex p,(z.val.1 i:ℤ):=(blockIndex p).symm.sum_comp (fun i=>(z.val.1 i:ℤ))
   rw [hsum]
   have hc:(Fintype.card (Block p):ℤ)=(p.exteriorCount:ℤ):=by exact_mod_cast card_blocks p
   linear_combination hg+hc
 · intro b
   have hs:=hn.2.2 ((blockIndex p).symm b)
   change 2<2*z.val.1 ((blockIndex p).symm b)+
     (((blockIndex p) ((blockIndex p).symm b)).val.card+z.val.2 ((blockIndex p).symm b)) at hs
   rw [(blockIndex p).apply_symm_apply] at hs
   change 1≤2*(gen b:ℤ)+cusps b+b.val.card-2
   dsimp only [gen,cusps]
   omega

/-- True two-sided source/coefficient bijection. ha is only the natural
case n>=a; the complementary source domain is separately proved empty. -/
def sourceNumericEquiv (ha:a≤n):ExteriorAllocation p g n h0 a≃NumericAllocation p g n h0 a where
 toFun:=toNumeric p g n h0 a
 invFun:=fromNumeric p g n h0 a ha
 left_inv E:=by
   apply Subtype.ext
   apply Prod.ext
   · funext b
     change E.val.1 (blockIndex p ((blockIndex p).symm b))=E.val.1 b
     rw [(blockIndex p).apply_symm_apply]
   · funext b
     change E.val.2 (blockIndex p ((blockIndex p).symm b))=E.val.2 b
     rw [(blockIndex p).apply_symm_apply]
 right_inv z:=by
   apply Subtype.ext
   apply Prod.ext
   · funext i
     change z.val.1 ((blockIndex p).symm (blockIndex p i))=z.val.1 i
     rw [(blockIndex p).symm_apply_apply]
   · apply Finsupp.ext
     intro i
     change z.val.2 ((blockIndex p).symm (blockIndex p i))=z.val.2 i
     rw [(blockIndex p).symm_apply_apply]

/-- The original cusp conservation makes the n<a branch empty, rather
than interpreting truncated n-a as an unintended nonempty coefficient. -/
theorem no_allocation_of_cusps_lt (ha:n<a)(E:ExteriorAllocation p g n h0 a):False:=by
 have h:=E.property.1
 omega

end WP.V5.ExteriorSeries

import Papers.WP.Proof.Local.OriginalExteriorCoefficientReindex.Weight

/-! Complete finite sums, not a comparison with an arbitrarily selected
coefficient family. The original Block-p allocation bijection is consumed
in both directions with no genus/cusp contribution dropped. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical BigOperators UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.ExteriorSeries
open WP.External WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.ExteriorSource WP.V5.SourceSlotRealization
open WP.V5.GenuineChildCut WP.V5.RawFibre WP.V5.RootFunctional
variable {k n:ℕ}(p:SlotPattern k){P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}

theorem numeric_sum_eq_genus_sum (g h0 a:ℕ)
 (y:PositiveLengths (Fintype.card p.Edge))(I:ℝ):
 (∑z:NumericAllocation p g n h0 a,
   labelledFunctionalTerm P G g n a z.val.1 (degree p) z.val.2 (physicalLengths p y) I)=
 labelledFunctionalGenusSum P G g n a (genusFamily p g h0) (degree p) (physicalLengths p y) I:=by
 let w:((BlockIndex p→ℕ)×(BlockIndex p→₀ℕ))→ℝ:=fun z=>
   labelledFunctionalTerm P G g n a z.1 (degree p) z.2 (physicalLengths p y) I
 have hs:(∑z:NumericAllocation p g n h0 a,w z.val)=
     ∑z∈numericPairs p g n h0 a,w z:=Finset.sum_coe_sort _ w
 change (∑z:NumericAllocation p g n h0 a,w z.val)=_
 rw [hs]
 simp only [w,numericPairs,Finset.sum_filter,
   labelledFunctionalGenusSum,labelledFunctionalAllocation]
 exact Finset.sum_product _ _ _

/-- Literal original allocation density equals the COMPLETE actual finite
coefficient family/cusp convolution, before applying any asymptotic result. -/
theorem original_sum_eq_genus_sum (F:FibreFamily G)(g h0 a:ℕ)(hr:Stable h0 (a+k))(ha:a≤n)
 (y:PositiveLengths (Fintype.card p.Edge))(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 let _ : Finite (ExteriorAllocation p g n h0 a):=finiteExteriorAllocation p g n h0 a hr
 let _ : Fintype (ExteriorAllocation p g n h0 a):=Fintype.ofFinite _
 (∑E:ExteriorAllocation p g n h0 a,
   rootIntegralAt p F h0 a hr y R hR j hj f*exteriorWeight (G:=G) p g h0 a E y/cuspVolume G g n)=
 labelledFunctionalGenusSum P G g n a (genusFamily p g h0) (degree p) (physicalLengths p y)
   (rootIntegralAt p F h0 a hr y R hR j hj f):=by
 dsimp only
 let _ : Finite (ExteriorAllocation p g n h0 a):=finiteExteriorAllocation p g n h0 a hr
 let _ : Fintype (ExteriorAllocation p g n h0 a):=Fintype.ofFinite _
 calc
  _=∑E:ExteriorAllocation p g n h0 a,
      labelledFunctionalTerm P G g n a (toNumeric p g n h0 a E).val.1 (degree p)
        (toNumeric p g n h0 a E).val.2 (physicalLengths p y)
        (rootIntegralAt p F h0 a hr y R hR j hj f):=by
    apply Finset.sum_congr rfl
    intro E _
    exact source_term_eq_functional p F g h0 a hr E y R hR j hj f
  _=∑z:NumericAllocation p g n h0 a,
      labelledFunctionalTerm P G g n a z.val.1 (degree p) z.val.2 (physicalLengths p y)
        (rootIntegralAt p F h0 a hr y R hR j hj f):=
    (sourceNumericEquiv p g n h0 a ha).sum_comp (fun z=>
      labelledFunctionalTerm P G g n a z.val.1 (degree p) z.val.2 (physicalLengths p y)
        (rootIntegralAt p F h0 a hr y R hR j hj f))
  _= _ :=numeric_sum_eq_genus_sum p g h0 a y _

end WP.V5.ExteriorSeries

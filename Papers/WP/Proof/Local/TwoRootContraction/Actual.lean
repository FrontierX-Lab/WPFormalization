import Papers.WP.Proof.Local.TwoRootContraction.Outside

/-! Actual eligible-cut specialization: exterior and auxiliary edge-cover
conditions are PROVED, not retained as desired source fields. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical BigOperators
namespace WP.V5.Stage1.TwoRootContraction
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SlotQuotient
variable {n r M k1 k2 : ℕ} (D : MulticurveCutData n r)
  (roots : Fin 2→Fin D.components) (he : PairCutCover.Eligible D M roots)
  (hc : D.ConnectedWithin Finset.univ) (g : ℕ)
  (hEuler : (∑v : Fin D.components,D.genus v)+r+1=g+D.components)
  (hLarge : 2*(M+2)<g)
  (labc : Fin k1≃CarrierSide D (roots 0)) (labd : Fin k2≃CarrierSide D (roots 1))

/-- ONE actual combined pattern, still with two literal slot-colour blocks.
No HasExterior or single-root/allIncident result premise survives. -/
def eligiblePattern : SlotPattern (k1+k2):=
  twoRootPattern D (roots 0) (roots 1) (fun hh=>(by decide : (0 : Fin 2)≠1) (he.1 hh)) labc labd
    (eligible_contracted_hasExterior D roots he hc g hEuler hLarge)

/-- Every original physical edge occurs once. Both self-loops and shared
seams are retained in the SAME actual input D, never an independent pair. -/
def eligibleEdgeEquiv : (eligiblePattern D roots he hc g hEuler hLarge labc labd).Edge≃Fin r:=
  patternEdgeEquiv D (roots 0) (roots 1) (fun hh=>(by decide : (0 : Fin 2)≠1) (he.1 hh)) labc labd
    (eligible_contracted_hasExterior D roots he hc g hEuler hLarge) (by
      intro e
      obtain ⟨b,i,hbi⟩:=he.2.2 e
      refine ⟨b,?_⟩
      fin_cases i
      · exact Or.inl hbi
      · exact Or.inr hbi)

/-- The TWO original physical length vectors are recovered from the SAME
pattern edge array, retaining shared seams and original root order. -/
theorem eligible_physical_root_vectors (x : Fin r→ℝ) :
    (∀i : Fin k1,(eligiblePattern D roots he hc g hEuler hLarge labc labd).slotLengths
      (fun e=>x (eligibleEdgeEquiv D roots he hc g hEuler hLarge labc labd e)) (Fin.castAdd k2 i)=
        x (labc i).val.1) ∧
    (∀i : Fin k2,(eligiblePattern D roots he hc g hEuler hLarge labc labd).slotLengths
      (fun e=>x (eligibleEdgeEquiv D roots he hc g hEuler hLarge labc labd e)) (Fin.natAdd k1 i)=
        x (labd i).val.1):=by
  exact ⟨fun i=>physical_slot_lengths_left D (roots 0) (roots 1) _ labc labd _ _ x i,
    fun i=>physical_slot_lengths_right D (roots 0) (roots 1) _ labc labd _ _ x i⟩

/-- Exactly ONE original physical Jacobian, internally supplied edge
coverage and exterior, without a spurious seam square or factor2. -/
theorem eligible_one_twist_jacobian (x : Fin r→ℝ) :
    (eligiblePattern D roots he hc g hEuler hLarge labc labd).twistJacobian
      (fun e=>x (eligibleEdgeEquiv D roots he hc g hEuler hLarge labc labd e))=∏e : Fin r,x e:=
  physical_twist_jacobian D (roots 0) (roots 1) _ labc labd _ _ x

/-- ALL original exterior vertices correspond to ONE combined pattern's
blocks. A component touching both roots occurs once, with its original
individual genus and all original cusp labels recoverable via the inverse. -/
def eligibleOutsideBlockEquiv : {v : Fin D.components //v≠roots 0 ∧ v≠roots 1}≃
    {b //b∈(eligiblePattern D roots he hc g hEuler hLarge labc labd).blocks}:=
  outsideBlockDictionary D (roots 0) (roots 1) (fun hh=>(by decide : (0 : Fin 2)≠1) (he.1 hh)) labc labd
    (eligible_contracted_hasExterior D roots he hc g hEuler hLarge) (by
      intro e
      obtain ⟨b,i,hbi⟩:=he.2.2 e
      refine ⟨b,?_⟩
      fin_cases i
      · exact Or.inl hbi
      · exact Or.inr hbi) hc

end WP.V5.Stage1.TwoRootContraction

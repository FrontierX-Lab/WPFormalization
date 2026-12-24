import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeReturningSpine
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualAngularRotation

/-! The original recorded returning spine has exactly the three named
outgoing darts at each of its two written endpoints. -/

noncomputable section
set_option autoImplicit false

open Set Function

namespace WP.V5.Stage1.LeafNeighborhood

open WP.Critical.ShortConfiguration WP.V5.Stage1.GeodesicNeighborhood

/-- The recorded edge intervals, and the closed old cuff, identify the
complete exact vertex fibres of a returning-arc ribbon. -/
theorem actual_returning_recorded_vertex_darts
    {X : Type*} [MetricSpace X] (N : EmbeddedNetwork.{_, 0} X)
    (f g : ℝ → X) (b L ell : ℝ)
    (E : RecordedThreeEdges N ![0,b,0] ![b,L,ell] ![f,f,g])
    (hne : f 0 ≠ f b) (hClose : f L = f 0) (hStart : g 0 = f 0) (hEnd : g ell = f b) :
    ∃ (dP : Fin 3 ≃ DartAt N (f 0)) (dQ : Fin 3 ≃ DartAt N (f b)),
      (∀ i, (dP i).val = (![ (E.index 0,false), (E.index 2,false), (E.index 1,true)]
        : Fin 3 → NetworkDart N) i) ∧
      (∀ i, (dQ i).val = (![ (E.index 1,false), (E.index 2,true), (E.index 0,true)]
        : Fin 3 → NetworkDart N) i) := by
  classical
  let D := E.index.prodCongr (Equiv.refl Bool)
  let A : Fin 3 → Fin 3 × Bool := ![(0,false),(2,false),(1,true)]
  let B : Fin 3 → Fin 3 × Bool := ![(1,false),(2,true),(0,true)]
  have hInjA : Injective A := by decide
  have hInjB : Injective B := by decide
  have hEvery : ∀ d : Fin 3 × Bool, (∃ i, A i = d) ∨ ∃ i, B i = d := by decide
  have hRead (j : Fin 3) (back : Bool) :
      dartStart N (D (j,back)) =
        (![f,f,g] : Fin 3 → ℝ → X) j
          (if back then (![b,L,ell] : Fin 3 → ℝ) j else (![0,b,0] : Fin 3 → ℝ) j) := by
    change N.curve (E.index j) (if back then N.finish (E.index j) else N.start (E.index j)) = _
    have hc : N.curve (E.index j) = (![f,f,g] : Fin 3 → ℝ → X) j := congrFun E.curve_eq j
    have hf : N.finish (E.index j) = (![b,L,ell] : Fin 3 → ℝ) j := congrFun E.finish_eq j
    have hs : N.start (E.index j) = (![0,b,0] : Fin 3 → ℝ) j := congrFun E.start_eq j
    rw [hc,hf,hs]
  have hStartA (i : Fin 3) : dartStart N (D (A i)) = f 0 := by
    fin_cases i
    · exact hRead 0 false
    · exact (hRead 2 false).trans hStart
    · exact (hRead 1 true).trans hClose
  have hStartB (i : Fin 3) : dartStart N (D (B i)) = f b := by
    fin_cases i
    · exact hRead 1 false
    · exact (hRead 2 true).trans hEnd
    · exact hRead 0 true
  let k (i : Fin 3) : DartAt N (f 0) := ⟨D (A i),hStartA i⟩
  let l (i : Fin 3) : DartAt N (f b) := ⟨D (B i),hStartB i⟩
  have hk : Bijective k := by
    refine ⟨fun _ _ h => hInjA (D.injective (congrArg Subtype.val h)),?_⟩
    intro d
    rcases hEvery (D.symm d.val) with ⟨i,hi⟩ | ⟨i,hi⟩
    · exact ⟨i,Subtype.ext ((congrArg D hi).trans (D.apply_symm_apply _))⟩
    · have he : D (B i) = d.val := (congrArg D hi).trans (D.apply_symm_apply _)
      exact (hne (d.property.symm.trans ((congrArg (dartStart N) he).symm.trans
        (hStartB i)))).elim
  have hl : Bijective l := by
    refine ⟨fun _ _ h => hInjB (D.injective (congrArg Subtype.val h)),?_⟩
    intro d
    rcases hEvery (D.symm d.val) with ⟨i,hi⟩ | ⟨i,hi⟩
    · have he : D (A i) = d.val := (congrArg D hi).trans (D.apply_symm_apply _)
      exact (hne ((hStartA i).symm.trans ((congrArg (dartStart N) he).trans d.property))).elim
    · exact ⟨i,Subtype.ext ((congrArg D hi).trans (D.apply_symm_apply _))⟩
  refine ⟨Equiv.ofBijective k hk,Equiv.ofBijective l hl,?_,?_⟩
  · intro i
    fin_cases i <;> rfl
  · intro i
    fin_cases i <;> rfl

end WP.V5.Stage1.LeafNeighborhood

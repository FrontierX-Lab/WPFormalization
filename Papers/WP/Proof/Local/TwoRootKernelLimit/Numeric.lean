import Papers.WP.Proof.Local.TwoRootKernelLimit.UniformUpper
import Papers.WP.Proof.Combinatorics.LeadingLimit.Uniform

/-! The already proved COMPLETE joint-kernel uniform limit, on the actual
independent two-root skeleton and full physical box, with its genuine
weighted NN integral upper-limit consumer. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory Filter
open scoped Classical ENNReal BigOperators Topology
namespace WP.V5.Stage1.PairKernelLimit
open WP.External WP.Critical WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PositivePairSource WP.V5.Stage1.JointPositiveKernel
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingLimit
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}

/-- Same complete actual jointKernel, not a product of separately chosen
one-root patterns. The two selected root degrees, root cover and cardinal
are derived from the TRUE independent finite incidence. -/
theorem actual_two_root_joint_kernel_integral_upper {k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (hConn : (twoRootSkeleton p (Equiv.refl _)).Connected)
    (h d : Fin (Fintype.card (Vertex p)+1)→ℕ)
    (st0 : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1))
    (st1 : WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2))
    (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun m=>(ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 lam))
    (W C : ℝ) (hW : 0≤W) (hC : 0≤C)
    (w : PositiveLengths (Fintype.card (SlotPattern.Edge p))→ℝ≥0∞)
    (hw : ∀x∈physicalBox (Fintype.card (SlotPattern.Edge p)) W,w x≤ENNReal.ofReal C) :
    ∀eps : ℝ,0<eps→∀ᶠm in atTop,
      (∫⁻x : PositiveLengths (Fintype.card (SlotPattern.Edge p)),
        w x*ENNReal.ofReal ((jointKernel P G (twoRootSkeleton p (Equiv.refl _))
          {selectedRoots p 0,selectedRoots p 1} h d (gs m) (ns m) x.val/
          cuspVolume G (gs m) (ns m))/(ns m : ℝ)^2)*∏i,ENNReal.ofReal (x.val i)
          ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) W))≤
        (∫⁻x : PositiveLengths (Fintype.card (SlotPattern.Edge p)),
          w x*ENNReal.ofReal (fixedModel P G (twoRootSkeleton p (Equiv.refl _))
            {selectedRoots p 0,selectedRoots p 1} h d lam x.val)*∏i,ENNReal.ofReal (x.val i)
            ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) W))+
          ENNReal.ofReal eps:=by
  let T:=twoRootSkeleton p (Equiv.refl (Fin (Fintype.card (SlotPattern.Edge p))))
  let U : Finset (Fin (Fintype.card (Vertex p)+1)):={selectedRoots p 0,selectedRoots p 1}
  have h01 : selectedRoots p 0≠selectedRoots p 1:=by
    intro hh
    exact (by decide : (0 : Fin 2)≠1) ((selectedRoots_injective p) hh)
  have hCard : U.card=2:=Finset.card_pair h01
  have hdeg0 : T.degree (selectedRoots p 0)=k1:=by
    change Fintype.card (CarrierSide (T.cutData (fun _=>0) (fun i : Fin 0=>Fin.elim0 i))
      (selectedRoots p 0))=k1
    simpa only [Fintype.card_fin] using
      (Fintype.card_congr (independentFirstLab p (Equiv.refl _) (fun _=>0) (fun i : Fin 0=>Fin.elim0 i))).symm
  have hdeg1 : T.degree (selectedRoots p 1)=k2:=by
    change Fintype.card (CarrierSide (T.cutData (fun _=>0) (fun i : Fin 0=>Fin.elim0 i))
      (selectedRoots p 1))=k2
    simpa only [Fintype.card_fin] using
      (Fintype.card_congr (independentSecondLab p (Equiv.refl _) (fun _=>0) (fun i : Fin 0=>Fin.elim0 i))).symm
  have hRoot : ∀i∈U,WP.Stable (h i) (T.degree i+d i):=by
    intro i hi
    change i∈({selectedRoots p 0,selectedRoots p 1} : Finset _) at hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · rw [hdeg0,Nat.add_comm]
      exact st0
    · rw [hdeg1,Nat.add_comm]
      exact st1
  have hCover : ∀e,T.edgeVertex (e,0)∈U ∨ T.edgeVertex (e,1)∈U:=by
    intro e
    obtain ⟨b,i,hbi⟩:=independent_two_root_edge_cover p (Equiv.refl _) e
    have hi : selectedRoots p i∈U:=by fin_cases i <;> simp [U]
    fin_cases b
    · exact Or.inl (hbi ▸ hi)
    · exact Or.inr (hbi ▸ hi)
  have hRaw:=actual_complete_kernel_fixed_density_uniform P G T hConn U (Or.inr hCard) h d hRoot hCover
    gs ns hg lam hlam hd W hW
  have hLim : TendstoUniformlyOn
      (fun m (x : PositiveLengths (Fintype.card (SlotPattern.Edge p)))=>
        (jointKernel P G T U h d (gs m) (ns m) x.val/cuspVolume G (gs m) (ns m))/(ns m : ℝ)^2)
      (fun x : PositiveLengths (Fintype.card (SlotPattern.Edge p))=>fixedModel P G T U h d lam x.val)
      atTop (physicalBox (Fintype.card (SlotPattern.Edge p)) W):=by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro eps heps
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hRaw) eps heps] with m hm
    intro x hx
    have hb : x.val∈{y : Fin (Fintype.card (SlotPattern.Edge p))→ℝ|∀e,y e∈Icc (0 : ℝ) W}:=
      fun e=>⟨(x.property e).le,hx e⟩
    simpa only [hCard] using hm x.val hb
  exact eventual_weighted_box_upper_of_uniform _ W C hW hC w _ _ hw hLim

end WP.V5.Stage1.PairKernelLimit

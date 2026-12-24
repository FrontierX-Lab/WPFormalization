import Papers.WP.Proof.Geometry.ActualFiniteCutInteriorPrimitives
import Papers.WP.Proof.Geometry.HyperbolicDisjointRepresentatives

/-! The actual finite geodesic family and its length budget in Lemma M.1.
Boundary classes are excluded using their real geometric trace. Repeated
classes are counted once in the length bound. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped ENNReal UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

open FiniteCut ConvexDomain PrimitiveAxisBridge FreeLoops

/-- Include an intrinsic loop of the cut piece in its complete subgroup
quotient via the canonical metric subspace inclusion. -/
def closedPieceLoopInOrbit {Γ : Subgroup SL(2, ℝ)} {C : Set ℍ}
    (f : ClosedLoop (Space Γ C)) : ClosedLoop (OrbitSurface Γ) where
  map := ⟨fun t => (f.map t).val, continuous_subtype_val.comp f.map.continuous⟩
  closed := congrArg Subtype.val f.closed

private theorem closedPieceLoopInOrbit_length {Γ : Subgroup SL(2, ℝ)} {C : Set ℍ}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f : ClosedLoop (Space Γ C)) : (closedPieceLoopInOrbit f).length = f.length := by
  rfl

private theorem closedPieceLoopInOrbit_trace {Γ : Subgroup SL(2, ℝ)} {C : Set ℍ}
    (f : ClosedLoop (Space Γ C)) :
    (closedPieceLoopInOrbit f).trace = Subtype.val '' f.trace := by
  exact Set.range_comp Subtype.val f.map

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

open Classical in
/-- For a genuine finite family of disjoint simple essential loops on an
actual cut piece, collect the distinct interior geodesic representatives.
They are simple and disjoint, and their total length is at most the total
length of the original interfaces. Removing further classes can only
decrease this length bound. -/
theorem finiteCut_geodesic_family_length_le
    (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F)
    {ι : Type*} [Fintype ι]
    (f : ι → ClosedLoop (Space (pieceGroup Δ F z) (pieceDomain Δ F z)))
    (hSimple : ∀ i, (f i).Simple)
    (hPositive : ∀ i, (closedPieceLoopInOrbit (f i)).PositiveHomotopyLength)
    (hDisjoint : Pairwise (fun i j => Disjoint (f i).trace (f j).trace)) :
    let Γ := pieceGroup Δ F z
    ∃ rep : ι → Classes.Primitive Γ,
      let family := (Finset.univ.image rep).filter
        (fun c => ¬Classes.trace Γ c ⊆ frontier (imageDomain Γ (pieceDomain Δ F z)))
      (∀ i, (primitiveLoop Γ (Classes.representative Γ (rep i))).UnorientedFreelyHomotopic
        (closedPieceLoopInOrbit (f i))) ∧
      (∀ c ∈ family,
        range (Classes.representative Γ c).axis ⊆ cutComponent Δ F z ∧
        InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
          (Ico 0 (Classes.length Γ c))) ∧
      (∀ c ∈ family, ∀ d ∈ family, c ≠ d →
        Disjoint (finiteCutTrace Δ hf F hs hd z hz c) (finiteCutTrace Δ hf F hs hd z hz d)) ∧
      (∑ c ∈ family, ENNReal.ofReal (Classes.length Γ c)) ≤ ∑ i, (f i).length := by
  intro Γ
  have hOrbitSimple (i : ι) : (closedPieceLoopInOrbit (f i)).Simple := by
    intro a ha b hb heq
    exact hSimple i ha hb (Subtype.ext heq)
  choose rep hRep hLen hMin using
    (fun i => exists_primitive_class_of_simple_positive Γ
      (closedPieceLoopInOrbit (f i)) (hOrbitSimple i) (hPositive i))
  refine ⟨rep, hRep, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨hcImage, hcInt⟩ := Finset.mem_filter.mp hc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hcImage
    exact ⟨interiorCutPrimitive_axis_subset Δ F z hz ⟨rep i, hcInt⟩,
      primitiveClass_simple_representative Γ _ _ (hOrbitSimple i) (hRep i)⟩
  · intro c hc d hd' hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc).1
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hd').1
    have hne' : i ≠ j := fun e => hne (congrArg rep e)
    have hsubDisjoint : Disjoint (closedPieceLoopInOrbit (f i)).trace
        (closedPieceLoopInOrbit (f j)).trace := by
      rw [closedPieceLoopInOrbit_trace, closedPieceLoopInOrbit_trace,
        Set.disjoint_image_iff Subtype.val_injective]
      exact hDisjoint hne'
    have hPhysical := primitiveClass_traces_disjoint_of_ne Γ _ _ hne _ _
      (hOrbitSimple i) (hOrbitSimple j) (hRep i) (hRep j) hsubDisjoint
    rw [← finiteCutTrace_values Δ hf F hs hd z hz (rep i),
      ← finiteCutTrace_values Δ hf F hs hd z hz (rep j)] at hPhysical
    exact Set.disjoint_left.mpr fun x hx hy =>
      Set.disjoint_left.mp hPhysical ⟨x, hx, rfl⟩ ⟨x, hy, rfl⟩
  · refine (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans ?_
    refine (Finset.sum_image_le_of_nonneg (fun _ _ => bot_le)).trans ?_
    exact Finset.sum_le_sum fun i _ => (hMin i _ (hRep i)).trans_eq
      (closedPieceLoopInOrbit_length (f i))

end WP.Spectral.RelativeGeodesic

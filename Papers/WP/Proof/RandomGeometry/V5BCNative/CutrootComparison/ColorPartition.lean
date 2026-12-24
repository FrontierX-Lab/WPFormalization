import Papers.WP.Proof.RandomGeometry.V5BCNative.RedSlots.All

/-! Literal cut-root and color events on the SAME native patch seed. The
published offspring law is not introduced as an arbitrary scalar measure. -/
noncomputable section
open MeasureTheory Set
namespace WP.V5.Brownian.BC.CutRootComparison
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot RedSlots

def degreeSet (K : ℕ) : Set RootBlobSeed := {d | blackPorts d.1=K}
def noRedDegreeSet (K : ℕ) : Set RootBlobSeed := {d | blackPorts d.1=K ∧ redBit d.1=0}
def cutRootSeedSet : Set RootBlobSeed := {d | ¬ RootPortRed d.1}
def cutRootDegreeSet (K : ℕ) : Set RootBlobSeed := {d | blackPorts d.1=K ∧ ¬ RootPortRed d.1}

theorem rootPortRed_redBit_one (p : PatchShape) (h : RootPortRed p) : redBit p=1 :=
  (redBit_one_iff p).mpr ⟨Sum.inl (),h⟩

theorem degreeSet_color_union (K : ℕ) : degreeSet K = noRedDegreeSet K ∪ redDegreeSet K := by
  ext d
  simp only [degreeSet,noRedDegreeSet,redDegreeSet,mem_ofPred_eq,mem_union]
  constructor
  · intro hK
    by_cases h0 : redBit d.1=0
    · exact Or.inl ⟨hK,h0⟩
    · exact Or.inr ⟨hK,by have := redBit_le_one d.1; omega⟩
  · rintro (⟨hK,_⟩ | ⟨hK,_⟩) <;> exact hK

theorem cutRootDegreeSet_color_union (K : ℕ) :
    cutRootDegreeSet K = noRedDegreeSet K ∪ blackRootRedSet K := by
  ext d
  simp only [cutRootDegreeSet,noRedDegreeSet,blackRootRedSet,mem_ofPred_eq,mem_union]
  constructor
  · rintro ⟨hK,hblack⟩
    by_cases h0 : redBit d.1=0
    · exact Or.inl ⟨hK,h0⟩
    · exact Or.inr ⟨hK,by have := redBit_le_one d.1; omega,hblack⟩
  · rintro (⟨hK,h0⟩ | ⟨hK,h1,hblack⟩)
    · refine ⟨hK,?_⟩
      intro hroot
      have := rootPortRed_redBit_one d.1 hroot
      omega
    · exact ⟨hK,hblack⟩

theorem noRed_red_disjoint (K : ℕ) : Disjoint (noRedDegreeSet K) (redDegreeSet K) := by
  rw [Set.disjoint_left]
  intro d h0 h1
  have h00 := h0.2
  have h11 := h1.2
  omega

theorem noRed_blackRed_disjoint (K : ℕ) : Disjoint (noRedDegreeSet K) (blackRootRedSet K) :=
by
  rw [Set.disjoint_left]
  intro d h0 h1
  have h00 := h0.2
  have h11 := h1.2.1
  omega

theorem measurableSet_degreeSet (K : ℕ) : MeasurableSet (degreeSet K) :=
  measurableSet_shapeEvent (fun p => blackPorts p=K)
theorem measurableSet_noRedDegreeSet (K : ℕ) : MeasurableSet (noRedDegreeSet K) :=
  measurableSet_shapeEvent (fun p => blackPorts p=K ∧ redBit p=0)
theorem measurableSet_cutRootSeedSet : MeasurableSet cutRootSeedSet :=
  measurableSet_shapeEvent (fun p => ¬ RootPortRed p)
theorem measurableSet_cutRootDegreeSet (K : ℕ) : MeasurableSet (cutRootDegreeSet K) :=
  measurableSet_shapeEvent (fun p => blackPorts p=K ∧ ¬ RootPortRed p)

end WP.V5.Brownian.BC.CutRootComparison

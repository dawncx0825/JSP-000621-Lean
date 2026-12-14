module

public import JSP621.ExampleData

/-! Independent finite counts for the model labels. The arbitrary-label
pair theorem uses the structural two-block argument and needs no count. -/

@[expose] public section
namespace JSP621.Example14

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16384 in
theorem minimum_count : ((V.powersetCard 6).filter (meets H)).card = 143 := by
  decide +kernel

end JSP621.Example14

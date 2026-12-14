import Median
import Median.Balance
import Median.Bounds
import Median.Circuit
import Median.Compiler
import Median.Cover
import Median.Encoding
import Median.Forms
import Median.Gap
import Median.Hash
import Median.Input
import Median.Isolation
import Median.Limits
import Median.LowerBound
import Median.Machine
import Median.Main
import Median.Oracle
import Median.Packing
import Median.Prenex
import Median.Quantifiers
import Median.Queries
import Median.Reduction
import Median.Scan
import Median.Search
import Median.Selectors
import Median.Shatter
import Median.Stopping
import Median.Stream
import Median.Synthesis
import Median.Tapes
import Median.Transfer
#print axioms Median.asymmetric
#print axioms Median.replacement
#print axioms Median.shrink
#print axioms Median.pivot
#print axioms Median.exactSearch
#print axioms Median.peel
#print axioms Median.budget
#print axioms Median.firstDiff
#print axioms Median.total
#print axioms Median.transLE
#print axioms Median.existsBalanced
#print axioms Median.start
#print axioms Median.fairTree
#print axioms Median.isolationArithmetic
#print axioms Median.Hash.extreme
#print axioms Median.Hash.tailSmall
#print axioms Median.Hash.transBefore
#print axioms Median.Hash.halfCenter
#print axioms Median.Hash.centralMass
#print axioms Median.Hash.reduction
#print axioms Median.Circuit.detCalls
#print axioms Median.Circuit.emptyUsed
#print axioms Median.Circuit.randCalls
#print axioms Median.Circuit.totalExpectedCalls
#print axioms Median.Circuit.timeoutMCSP
#print axioms Median.Circuit.fits
#print axioms Median.Circuit.padded
#print axioms Median.Circuit.bounded
#print axioms Median.Circuit.initialMem
#print axioms Median.Circuit.rebuild
#print axioms Median.Circuit.restore
#print axioms Median.Circuit.decode
#print axioms Median.Circuit.searchMCSP
#print axioms Median.Circuit.zeroError
#print axioms Median.Compiler.wireEval
#print axioms Median.Compiler.deadline
#print axioms Median.Compiler.polySize
#print axioms Median.Compiler.compiledEval
#print axioms Median.Compiler.compile2
#print axioms Median.Compiler.compile3
#print axioms Median.Hash.collision
#print axioms Median.Hash.badHalf
#print axioms Median.Hash.coverExists
#print axioms Median.Hash.coverBound
#print axioms Median.Encoding.binary2
#print axioms Median.Encoding.binary3
#print axioms Median.Forms.existenceSpec
#print axioms Median.Forms.extensionSpec
#print axioms Median.Forms.twoSpec
#print axioms Median.Forms.thresholdSpec
#print axioms Median.Forms.selectionSpec
#print axioms Median.Hash.tupleCount
#print axioms Median.Hash.overhead
#print axioms Median.Hash.amplify
#print axioms Median.Hash.smallCert
#print axioms Median.Hash.largeNoCert
#print axioms Median.Hash.subVec
#print axioms Median.Hash.addDiag
#print axioms Median.Hash.triangular
#print axioms Median.Hash.addCut
#print axioms Median.Hash.joint
#print axioms Median.Hash.fibers
#print axioms Median.Hash.bits
#print axioms Median.Hash.marginal
#print axioms Median.Hash.pair
#print axioms Median.Hash.nested
#print axioms Median.Input.drainSpec
#print axioms Median.Input.readSpec
#print axioms Median.Input.readBad
#print axioms Median.Input.wrongLength
#print axioms Median.Input.onlineRefines
#print axioms Median.Input.streamSpec
#print axioms Median.Hash.soloSpec
#print axioms Median.Hash.perCode
#print axioms Median.Hash.mass
#print axioms Median.Hash.scale
#print axioms Median.Hash.inherits
#print axioms Median.Hash.probability
#print axioms Median.Hash.posTapes
#print axioms Median.Hash.diesOut
#print axioms Median.Hash.costMono
#print axioms Median.Hash.meanLimit
#print axioms Median.LowerBound.newest
#print axioms Median.LowerBound.fork
#print axioms Median.LowerBound.strings
#print axioms Median.LowerBound.average
#print axioms Median.LowerBound.opposite
#print axioms Median.LowerBound.atMost
#print axioms Median.LowerBound.regime
#print axioms Median.LowerBound.detLower
#print axioms Median.LowerBound.fixedPrefix
#print axioms Median.LowerBound.randomLower
#print axioms Median.Circuit.roundTrip
#print axioms Median.Circuit.nonemptySpec
#print axioms Median.Circuit.base
#print axioms Median.Circuit.suffix
#print axioms Median.Circuit.simulate
#print axioms Median.Circuit.detCorrect
#print axioms Median.Circuit.randRefines
#print axioms Median.Circuit.randCorrect
#print axioms Median.Circuit.longer
#print axioms Median.Circuit.aggregateMono
#print axioms Median.Circuit.expectedQueries
#print axioms Median.Circuit.almostSure
#print axioms Median.Circuit.mainDet
#print axioms Median.Circuit.mainRandom
#print axioms Median.Oracle.recoverExact
#print axioms Median.Oracle.compact
#print axioms Median.Oracle.width
#print axioms Median.Oracle.oneSpec
#print axioms Median.Oracle.twoSpec
#print axioms Median.Packing.copyField
#print axioms Median.Packing.field
#print axioms Median.Packing.extendSlot
#print axioms Median.Packing.pack
#print axioms Median.Prenex.testSpec
#print axioms Median.Hash.domainMem
#print axioms Median.Hash.normalCover
#print axioms Median.Hash.tensorDomain
#print axioms Median.Hash.levelSpec
#print axioms Median.Hash.compareSpec
#print axioms Median.Circuit.bucketMem
#print axioms Median.Circuit.prefixSpec
#print axioms Median.Circuit.pairSpec
#print axioms Median.Circuit.depthSpec
#print axioms Median.Circuit.sizeSpec
#print axioms Median.Circuit.selectSpec
#print axioms Median.Circuit.rebuildDSpec
#print axioms Median.Circuit.rebuildRSpec
#print axioms Median.Reduction.exactBinary
#print axioms Median.Reduction.exactWidth
#print axioms Median.Reduction.preserves
#print axioms Median.Reduction.toCircuit
#print axioms Median.Circuit.scanNone
#print axioms Median.Circuit.scanFirst
#print axioms Median.Circuit.scanRefines
#print axioms Median.Circuit.progress
#print axioms Median.Hash.few
#print axioms Median.Hash.medianCode
#print axioms Median.Hash.adjacent
#print axioms Median.Hash.estimate
#print axioms Median.Hash.passingExists
#print axioms Median.Hash.passingCentral
#print axioms Median.Hash.wordInj
#print axioms Median.Hash.pickSpec
#print axioms Median.Hash.deterministic
#print axioms Median.Hash.emptyAtSpec
#print axioms Median.Hash.deepestSearch
#print axioms Median.Hash.uniqueBucket
#print axioms Median.Hash.randomRecovery
#print axioms Median.Hash.viableMem
#print axioms Median.Hash.boundedSide
#print axioms Median.Hash.candidateSpec
#print axioms Median.Shatter.splitInj
#print axioms Median.Shatter.shatter
#print axioms Median.Shatter.tenLinear
#print axioms Median.Shatter.quadratic
#print axioms Median.Shatter.params
#print axioms Median.Shatter.widthBudget
#print axioms Median.Shatter.fullPrefix
#print axioms Median.Hash.rankExists
#print axioms Median.Hash.existsFuel
#print axioms Median.Hash.fuelBound
#print axioms Median.Hash.monotoneFuel
#print axioms Median.Hash.fuelDrop
#print axioms Median.Hash.stepMono
#print axioms Median.Hash.stepGood
#print axioms Median.Hash.drift
#print axioms Median.Hash.expected
#print axioms Median.Hash.truncated
#print axioms Median.Hash.tailBound
#print axioms Median.Hash.timeout
#print axioms Median.Hash.chosenR
#print axioms Median.Hash.driveSound
#print axioms Median.Hash.deterministicEnds
#print axioms Median.Hash.deterministicSearch
#print axioms Median.Hash.randomizedSearch
#print axioms Median.Synthesis.treeEval
#print axioms Median.Synthesis.treeCost
#print axioms Median.Synthesis.bankEval
#print axioms Median.Synthesis.bankCost
#print axioms Median.Synthesis.columnsEval
#print axioms Median.Synthesis.columnsCost
#print axioms Median.Hash.lateStep
#print axioms Median.Hash.splitTapes
#print axioms Median.Hash.actualTimeout
#print axioms Median.Hash.actualCost
#print axioms Median.Hash.cappedSearch
#print axioms Median.Transfer.indexLt
#print axioms Median.Transfer.structureOK
#print axioms Median.Transfer.realizes
#print axioms Median.Transfer.nextVal
#print axioms Median.Transfer.lengthVal
#print axioms Median.Transfer.stable
#print axioms Median.Transfer.constVal
#print axioms Median.Transfer.inputVal
#print axioms Median.Transfer.gateVal
#print axioms Median.Transfer.evalAt
#print axioms Median.Transfer.transfer
#print axioms Pnp3.Complexity.Uniform.V1.Circuit.runCircuit_accept_iff
#print axioms Pnp3.Complexity.Uniform.V1.Circuit.runCircuit_eval_of_decidesAt
#print axioms Pnp3.Complexity.Uniform.V1.Circuit.runCircuit_size_le_poly

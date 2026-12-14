import Median
import Median.Balance
import Median.Boolean
import Median.Bounds
import Median.Circuit
import Median.Compiler
import Median.Cover
import Median.CoverCode
import Median.CoverLength
import Median.Encoding
import Median.Executable
import Median.Fixed
import Median.Forms
import Median.Gap
import Median.GateLength
import Median.Gates
import Median.Growth
import Median.Guarantees
import Median.Hash
import Median.HashLength
import Median.IID
import Median.Infinite
import Median.Input
import Median.Isolation
import Median.Limits
import Median.LowerBound
import Median.Machine
import Median.Main
import Median.Matrix
import Median.Measure
import Median.Oracle
import Median.Packing
import Median.Parity
import Median.Ports
import Median.Prenex
import Median.Quantifiers
import Median.Queries
import Median.Reduction
import Median.Resources
import Median.Scan
import Median.Search
import Median.Selectors
import Median.Shatter
import Median.Size
import Median.Stopping
import Median.Straight
import Median.Stream
import Median.Synthesis
import Median.TapeIO
import Median.Tapes
import Median.Traffic
import Median.Transcript
import Median.Transfer
import Median.Wire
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
#print axioms Median.Boolean.translation
#print axioms Median.Boolean.qbf3
#print axioms Median.Boolean.qbf2
#print axioms Median.Boolean.bytes
#print axioms Median.Boolean.genericBudget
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
#print axioms Median.CoverCode.compEv
#print axioms Median.CoverCode.budgetEv
#print axioms Median.CoverCode.boolNot
#print axioms Median.CoverCode.checkerEv
#print axioms Median.CoverLength.coverBound
#print axioms Median.CoverLength.viabilityBound
#print axioms Median.CoverLength.sideBound
#print axioms Median.Encoding.binary2
#print axioms Median.Encoding.binary3
#print axioms Median.Executable.call3
#print axioms Median.Executable.call2
#print axioms Median.Executable.chooseDSpec
#print axioms Median.Executable.chooseRSpec
#print axioms Median.Executable.engineEq
#print axioms Median.Executable.detStream
#print axioms Median.Executable.randStream
#print axioms Median.Fixed.twoTruth
#print axioms Median.Fixed.check2
#print axioms Median.Fixed.check3
#print axioms Median.Fixed.direct
#print axioms Median.Fixed.arity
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
#print axioms Median.GateLength.fieldW
#print axioms Median.GateLength.fields
#print axioms Median.GateLength.checkBound
#print axioms Median.GateLength.stepBound
#print axioms Median.GateLength.simBound
#print axioms Median.GateLength.allowedBound
#print axioms Median.Gates.checkEv
#print axioms Median.Gates.stepEv
#print axioms Median.Gates.pushing
#print axioms Median.Gates.inputsEv
#print axioms Median.Gates.gatesEv
#print axioms Median.Gates.simEv
#print axioms Median.Gates.simNat
#print axioms Median.Gates.allowedEv
#print axioms Median.Growth.agrees
#print axioms Median.Growth.polynomial
#print axioms Median.Growth.envelope
#print axioms Median.Growth.length
#print axioms Median.Guarantees.exact
#print axioms Median.Guarantees.malformed
#print axioms Median.Guarantees.same
#print axioms Median.Guarantees.zeroError
#print axioms Median.Guarantees.capped
#print axioms Median.Guarantees.lasVegas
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
#print axioms Median.HashLength.sameBound
#print axioms Median.HashLength.hashBound
#print axioms Median.HashLength.cutBound
#print axioms Median.HashLength.hitBound
#print axioms Median.HashLength.budgetBound
#print axioms Median.HashLength.keyBound
#print axioms Median.HashLength.longBound
#print axioms Median.HashLength.componentBound
#print axioms Median.IID.obs
#print axioms Median.IID.mass
#print axioms Median.IID.average
#print axioms Median.IID.prob
#print axioms Median.IID.converge
#print axioms Median.Infinite.timeoutLaw
#print axioms Median.Infinite.stops
#print axioms Median.Infinite.stable
#print axioms Median.Infinite.stableAfter
#print axioms Median.Infinite.growing
#print axioms Median.Infinite.terminates
#print axioms Median.Infinite.expectedCalls
#print axioms Median.Infinite.usedMore
#print axioms Median.Infinite.expectedAttempts
#print axioms Median.Infinite.increment
#print axioms Median.Infinite.prefixAttempts
#print axioms Median.Infinite.deadline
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
#print axioms Median.Matrix.viableOK
#print axioms Median.Matrix.sideOK
#print axioms Median.Matrix.longEv
#print axioms Median.Matrix.initSpec
#print axioms Median.Matrix.extSpec
#print axioms Median.Matrix.pairSpec
#print axioms Median.Matrix.countSpec
#print axioms Median.Matrix.selectSpec
#print axioms Median.Measure.mOp
#print axioms Median.Measure.mMux
#print axioms Median.Measure.mVal
#print axioms Median.Measure.mPort
#print axioms Median.Measure.mReg
#print axioms Median.Measure.mClear
#print axioms Median.Measure.mPush
#print axioms Median.Measure.lit
#print axioms Median.Measure.litPow
#print axioms Median.Measure.litPow'
#print axioms Median.Measure.mTT
#print axioms Median.Measure.mZero
#print axioms Median.Measure.rFixed
#print axioms Median.Measure.fieldM
#print axioms Median.Measure.everyM
#print axioms Median.Measure.finM
#print axioms Median.Measure.pushed
#print axioms Median.Measure.startsM
#print axioms Median.Measure.atStart
#print axioms Median.Measure.shifted
#print axioms Median.Measure.indexed
#print axioms Median.Measure.atRef
#print axioms Median.Measure.atNum
#print axioms Median.Oracle.recoverExact
#print axioms Median.Oracle.compact
#print axioms Median.Oracle.width
#print axioms Median.Oracle.oneSpec
#print axioms Median.Oracle.twoSpec
#print axioms Median.Packing.copyField
#print axioms Median.Packing.field
#print axioms Median.Packing.extendSlot
#print axioms Median.Packing.pack
#print axioms Median.Parity.conjEv
#print axioms Median.Parity.parityEv
#print axioms Median.Parity.sameEv
#print axioms Median.Parity.keySpec
#print axioms Median.Parity.constSpec
#print axioms Median.Parity.hashEv
#print axioms Median.Parity.cutEv
#print axioms Median.Parity.hitEv
#print axioms Median.Parity.startsEv
#print axioms Median.Parity.prefixEv
#print axioms Median.Ports.root
#print axioms Median.Ports.fst
#print axioms Median.Ports.snd
#print axioms Median.Ports.sub
#print axioms Median.Ports.vec
#print axioms Median.Ports.num
#print axioms Median.Ports.bit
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
#print axioms Median.Resources.visits
#print axioms Median.Resources.literalBound
#print axioms Median.Resources.boolBound
#print axioms Median.Resources.opBound
#print axioms Median.Resources.outBound
#print axioms Median.Resources.positive
#print axioms Median.Resources.valueBits
#print axioms Median.Resources.peakBound
#print axioms Median.Resources.matrixBudget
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
#print axioms Median.Size.initBound
#print axioms Median.Size.hitPrice
#print axioms Median.Size.extBound
#print axioms Median.Size.pairBound
#print axioms Median.Size.countBound
#print axioms Median.Size.selectBound
#print axioms Median.Size.queryLength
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
#print axioms Median.Straight.flagBit
#print axioms Median.Straight.flagZero
#print axioms Median.Straight.testAnd
#print axioms Median.Straight.testOr
#print axioms Median.Straight.testNeg
#print axioms Median.Straight.testEq
#print axioms Median.Straight.testLt
#print axioms Median.Straight.testLe
#print axioms Median.Straight.testVal
#print axioms Median.Straight.testMux
#print axioms Median.Straight.evVal
#print axioms Median.Straight.everyEv
#print axioms Median.Straight.fixedRep
#print axioms Median.Straight.bitFlag
#print axioms Median.Straight.fieldEv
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
#print axioms Median.TapeIO.cleared
#print axioms Median.TapeIO.written
#print axioms Median.TapeIO.delivered
#print axioms Median.TapeIO.replay
#print axioms Median.TapeIO.wipeCost
#print axioms Median.TapeIO.cycles
#print axioms Median.TapeIO.cyclesLe
#print axioms Median.TapeIO.faithful
#print axioms Median.TapeIO.detIO
#print axioms Median.TapeIO.randIO
#print axioms Median.TapeIO.randCycles
#print axioms Median.Hash.lateStep
#print axioms Median.Hash.splitTapes
#print axioms Median.Hash.actualTimeout
#print axioms Median.Hash.actualCost
#print axioms Median.Hash.cappedSearch
#print axioms Median.Traffic.readSize
#print axioms Median.Traffic.readLength
#print axioms Median.Traffic.bounded
#print axioms Median.Traffic.count
#print axioms Median.Traffic.detTraffic
#print axioms Median.Traffic.randomTraffic
#print axioms Median.Transcript.volumeLe
#print axioms Median.Transcript.join
#print axioms Median.Transcript.recordSpec
#print axioms Median.Transcript.billDSpec
#print axioms Median.Transcript.billRSpec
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
#print axioms Median.Wire.unSpec
#print axioms Median.Wire.readSpec
#print axioms Median.Wire.numLen
#print axioms Median.Wire.numPos
#print axioms Median.Wire.opRound
#print axioms Median.Wire.unaryLength
#print axioms Median.Wire.decodeSpec
#print axioms Median.Wire.round
#print axioms Median.Wire.direct3
#print axioms Median.Wire.direct2
#print axioms Pnp3.Complexity.Uniform.V1.Circuit.runCircuit_accept_iff
#print axioms Pnp3.Complexity.Uniform.V1.Circuit.runCircuit_eval_of_decidesAt
#print axioms Pnp3.Complexity.Uniform.V1.Circuit.runCircuit_size_le_poly
